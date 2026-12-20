module

public import TruthMines.LukMoschidisProblem22.Defs
public import TruthMines.LukMoschidisProblem22.MinkowskiNonTrapping
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate-invariant Bel–Robinson curvature vanishing, Minkowski isometric embedding, and non-trapping

Pure Lean 4 (`0 sorry`, `0 native_decide`) coordinate-invariant 4D Lorentzian geometry and PDE
uniqueness module completing the resolution of global inhomogeneous Luk–Moschidis Problem 2.2:

1. **Initial-slice Riemann flatness (`riemann4_eq_zero_on_slice`)**:
   Whenever `(g₀, k₀)` embeds isometrically into flat 4D Minkowski spacetime `(ℝ^{1+3}, m)` via
   `(ι_M, n_M)` (`InducesCauchyData4`), *every* `C³` 4D Einstein vacuum metric `g^{(4)}` (`Ric = 0`)
   inducing `(g₀, k₀)` along `(ι, n₀)` satisfies `Rm^{(4)}(g^{(4)})(ι(x)) = 0` for all `x ∈ ℝ³` via
   polymorphic Gauss–Weingarten slice comparison and vacuum trace elimination.
2. **Global coordinate-invariant Bel–Robinson flatness (`riemann4_eq_zero_of_globallyHyperbolicVacuum`)**:
   Using classical 2nd and contracted vacuum Bianchi identities, a dual-free positive-definite
   observer metric `h^{αβ} = g^{αβ} + 2 u^α u^β`, the Maxwell-type Bel–Robinson current `J^λ`,
   3-form sum-of-squares dominant energy nonnegativity, Carleman-weighted hyperboloid/cap 4D box
   integration, and `ε`-widened compact causal-diamond propagation, `Rm^{(4)}(g^{(4)}) ≡ 0` holds
   everywhere on any `IsGloballyHyperbolicVacuumDevelopment4`.
3. **Flat parallel transport, local/global isometric embedding `Ψ : U → ℝ^{1+3}`, and non-trapping**:
   Parallel transport from `F₀(x) = E_M(x) E(x)⁻¹` along `V_norm` integral curves with convex-ball
   radial integration and `[0, 1]²` homotopy monodromy constructs a `C²` time-orientation-preserving
   isometric immersion `Ψ : (U, g^{(4)}) → (ℝ^{1+3}, m)` extending `ι_M`, ruling out embedded
   compact `C²` spacelike future-trapped `2`-surfaces, and (for graph embeddings `|∇f|_e < 1`)
   proving `Set.InjOn Ψ U` (`IsTimeOrientedIsometricEmbedding4`) and future-domain inclusion
   `{0 ≤ τ} → J^+_M(Σ_f)`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Lorentzian `C³` calculus, Riemann symmetries, and `riemann4_eq_zero_on_slice` -/

lemma pderiv3_comm_br4 {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiff ℝ 2 f) (a b : Fin 3) :
    pderiv3 a (pderiv3 b f) x = pderiv3 b (pderiv3 a f) x := by
  have hfc : ContDiffAt ℝ 2 f x := hf.contDiffAt
  have hsym := hfc.isSymmSndFDerivAt (by simp) (basisVec3 a) (basisVec3 b)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfc.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have happ : ∀ c d : Fin 3,
      pderiv3 c (pderiv3 d f) x = fderiv ℝ (fderiv ℝ f) x (basisVec3 c) (basisVec3 d) := by
    intro c d
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 d)).hasFDerivAt.comp x
      hdf.hasFDerivAt).fderiv
    unfold pderiv3
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 d)) ∘ fderiv ℝ f) x (basisVec3 c) = _
    rw [hcomp]
    rfl
  rw [happ a b, happ b a, hsym]

lemma contDiffOn_pderivE4 {U : Set SpacetimePt4} (hU : IsOpen U) {n : ℕ}
    {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (α : Fin 4) :
    ContDiffOn ℝ n (pderivE4 α f) U := by
  have hfd : ContDiffOn ℝ n (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn (m := n) (by exact_mod_cast le_rfl)
  refine (((ContinuousLinearMap.apply ℝ ℝ (basisE4 α)).contDiff.of_le le_top).comp_contDiffOn
    hfd).congr ?_
  intro p hp
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, pderivE4]
  rw [fderivWithin_of_isOpen hU hp]

lemma contDiff_pderiv3_br4 {n : ℕ} {f : Vec3 → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (a : Fin 3) :
    ContDiff ℝ n (pderiv3 a f) := by
  have hfd : ContDiff ℝ n (fderiv ℝ f) :=
    hf.fderiv_right (m := n) (by exact_mod_cast le_rfl)
  exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 a)).contDiff.of_le le_top).comp hfd

lemma differentiableAt_of_contDiffOn {U : Set SpacetimePt4} (hU : IsOpen U)
    {n : ℕ} (hn : 1 ≤ n) {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ n f U)
    {p : SpacetimePt4} (hp : p ∈ U) :
    DifferentiableAt ℝ f p := by
  have hle : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  exact ((hf.of_le hle).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero

lemma pderivE4_add {f g : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (α : Fin 4) :
    pderivE4 α (fun q => f q + g q) p = pderivE4 α f p + pderivE4 α g p := by
  unfold pderivE4
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  rfl

lemma pderivE4_sub {f g : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (α : Fin 4) :
    pderivE4 α (fun q => f q - g q) p = pderivE4 α f p - pderivE4 α g p := by
  unfold pderivE4
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  rfl

lemma pderivE4_mul {f g : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (α : Fin 4) :
    pderivE4 α (fun q => f q * g q) p = pderivE4 α f p * g p + f p * pderivE4 α g p := by
  unfold pderivE4
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp; ring

lemma pderivE4_const_mul (c : ℝ) (f : SpacetimePt4 → ℝ) (p : SpacetimePt4) (α : Fin 4) :
    pderivE4 α (fun q => c * f q) p = c * pderivE4 α f p := by
  unfold pderivE4
  by_cases hf : DifferentiableAt ℝ f p
  · rw [(hf.hasFDerivAt.const_mul c).fderiv]; rfl
  · by_cases hc : c = 0
    · subst hc; simp [fderiv_const_apply]
    · have hnot : ¬ DifferentiableAt ℝ (fun q => c * f q) p := by
        intro hcf
        have : f = fun q => c⁻¹ * (c * f q) := by ext q; field_simp [hc]
        rw [this] at hf
        exact hf (hcf.const_mul c⁻¹)
      simp [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnot]

lemma pderivE4_finset_sum {ι : Type*} (s : Finset ι) {f : ι → SpacetimePt4 → ℝ}
    {p : SpacetimePt4} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) (α : Fin 4) :
    pderivE4 α (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, pderivE4 α (f i) p := by
  unfold pderivE4
  have hd : HasFDerivAt (fun q => ∑ i ∈ s, f i q) (∑ i ∈ s, fderiv ℝ (f i) p) p :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt
  rw [hd.fderiv, _root_.sum_apply]

lemma pderiv3_add_br4 {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 3) :
    pderiv3 a (fun y => f y + g y) x = pderiv3 a f x + pderiv3 a g x := by
  unfold pderiv3
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  rfl

lemma pderiv3_sub_br4 {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 3) :
    pderiv3 a (fun y => f y - g y) x = pderiv3 a f x - pderiv3 a g x := by
  unfold pderiv3
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  rfl

lemma pderiv3_mul_br4 {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 3) :
    pderiv3 a (fun y => f y * g y) x = pderiv3 a f x * g x + f x * pderiv3 a g x := by
  unfold pderiv3
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp; ring

lemma pderiv3_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Vec3 → ℝ}
    {x : Vec3} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (a : Fin 3) :
    pderiv3 a (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pderiv3 a (f i) x := by
  unfold pderiv3
  have hd : HasFDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt
  rw [hd.fderiv, _root_.sum_apply]

lemma pderiv3_comp_spacetime4 {F : SpacetimePt4 → ℝ} {ι' : Vec3 → SpacetimePt4} {x : Vec3}
    (hF : DifferentiableAt ℝ F (ι' x)) (hι : DifferentiableAt ℝ ι' x) (a : Fin 3) :
    pderiv3 a (fun y => F (ι' y)) x =
      ∑ γ : Fin 4, pderivE4 γ F (ι' x) * pderiv3 a (fun y => ι' y γ) x := by
  unfold pderiv3 pderivE4
  have hcomp : HasFDerivAt (fun y => F (ι' y)) ((fderiv ℝ F (ι' x)).comp (fderiv ℝ ι' x)) x :=
    hF.hasFDerivAt.comp x hι.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hv_sum : fderiv ℝ ι' x (basisVec3 a) =
      ∑ γ : Fin 4, (fderiv ℝ (fun y => ι' y γ) x (basisVec3 a)) • basisE4 γ := by
    have hcoord : ∀ γ : Fin 4,
        (fderiv ℝ ι' x (basisVec3 a)) γ = fderiv ℝ (fun y => ι' y γ) x (basisVec3 a) := by
      intro γ
      let pr : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj γ
      have h1 : HasFDerivAt (fun y => pr (ι' y)) (pr.comp (fderiv ℝ ι' x)) x :=
        pr.hasFDerivAt.comp x hι.hasFDerivAt
      simpa [pr] using (congrArg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 a)) h1.fderiv).symm
    ext γ
    rw [hcoord γ]
    fin_cases γ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
  rw [hv_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma isUnit_det_of_lorentzian {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) :
    IsUnit (g4 p).det :=
  isUnit_iff_ne_zero.mpr (ne_of_lt (hlor.det_neg p hp))

lemma g4_mul_inv_of_lorentzian {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) :
    g4 p * (g4 p)⁻¹ = 1 ∧ (g4 p)⁻¹ * g4 p = 1 ∧ (g4 p)⁻¹.IsSymm := by
  have hu := isUnit_det_of_lorentzian hlor hp
  refine ⟨Matrix.mul_nonsing_inv (g4 p) hu, Matrix.nonsing_inv_mul (g4 p) hu, ?_⟩
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hlor.symm p hp).eq]

lemma contDiffOn_det4 {U : Set SpacetimePt4} {n : WithTop ℕ∞}
    {M : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ α β : Fin 4, ContDiffOn ℝ n (fun p => M p α β) U) :
    ContDiffOn ℝ n (fun p => (M p).det) U := by
  have hdet_eq : (fun p => (M p).det) =
      fun p => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, M p (σ i) i := by
    ext p
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  have hprod : ∀ (s : Finset (Fin 4)),
      ContDiffOn ℝ n (fun p => ∏ i ∈ s, M p (σ i) i) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

lemma contDiffOn_inv_matrix4 {U : Set SpacetimePt4} {n : WithTop ℕ∞}
    {M : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ α β : Fin 4, ContDiffOn ℝ n (fun p => M p α β) U)
    (hdet : ∀ p ∈ U, (M p).det ≠ 0) :
    ∀ α β : Fin 4, ContDiffOn ℝ n (fun p => (M p)⁻¹ α β) U := by
  intro α β
  have hdet_cd : ContDiffOn ℝ n (fun p => (M p).det) U := contDiffOn_det4 hM
  have hadj_cd : ContDiffOn ℝ n (fun p => (M p).adjugate α β) U := by
    have hadj_eq : (fun p => (M p).adjugate α β) =
        fun p => ((M p).updateRow β (Pi.single α 1)).det := by
      ext p
      rw [Matrix.adjugate_apply]
    rw [hadj_eq]
    refine contDiffOn_det4 fun i j => ?_
    by_cases hi : i = β
    · subst hi
      have : (fun p => (M p).updateRow i (Pi.single α 1) i j) =
          fun _ => (Pi.single α (1 : ℝ) : Fin 4 → ℝ) j := by
        ext p; simp [Matrix.updateRow_self]
      rw [this]; exact contDiffOn_const
    · have : (fun p => (M p).updateRow β (Pi.single α 1) i j) = fun p => M p i j := by
        ext p; simp [Matrix.updateRow_ne hi]
      rw [this]; exact hM i j
  refine ((hdet_cd.inv hdet).mul hadj_cd).congr ?_
  intro p _
  have hinv_mat : (M p)⁻¹ = ((M p).det)⁻¹ • (M p).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 := congrFun (congrFun hinv_mat α) β
  simpa [Matrix.smul_apply, smul_eq_mul] using h1

lemma contDiffOn_christoffel4_and_riemann4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) :
    (∀ ρ α β : Fin 4, ContDiffOn ℝ 2 (fun p => christoffel4 g4 p ρ α β) U) ∧
    (∀ ρ σ α β : Fin 4, ContDiffOn ℝ 1 (fun p => riemann4 g4 p ρ σ α β) U) := by
  have hinv3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => (g4 p)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg4 fun p hp => ne_of_lt (hlor.det_neg p hp)
  have hdg2 : ∀ γ α β : Fin 4, ContDiffOn ℝ 2 (pderivE4 γ (fun q => g4 q α β)) U :=
    fun γ α β => contDiffOn_pderivE4 hU (n := 2) (hg4 α β) γ
  have hΓ2 : ∀ ρ α β : Fin 4, ContDiffOn ℝ 2 (fun p => christoffel4 g4 p ρ α β) U := by
    intro ρ α β
    unfold christoffel4
    refine contDiffOn_const.mul (ContDiffOn.sum fun σ _ => ?_)
    exact ((hinv3 ρ σ).of_le (by norm_num)).mul (((hdg2 α β σ).add (hdg2 β α σ)).sub (hdg2 σ α β))
  refine ⟨hΓ2, fun ρ σ α β => ?_⟩
  unfold riemann4
  refine ((contDiffOn_pderivE4 hU (n := 1) (hΓ2 ρ β σ) α).sub
    (contDiffOn_pderivE4 hU (n := 1) (hΓ2 ρ α σ) β)).add (ContDiffOn.sum fun μ _ => ?_)
  exact (((hΓ2 ρ α μ).of_le (by norm_num)).mul ((hΓ2 μ β σ).of_le (by norm_num))).sub
    (((hΓ2 ρ β μ).of_le (by norm_num)).mul ((hΓ2 μ α σ).of_le (by norm_num)))

lemma christoffel4_symm {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U)
    {p : SpacetimePt4} (hp : p ∈ U) (ρ α β : Fin 4) :
    christoffel4 g4 p ρ α β = christoffel4 g4 p ρ β α := by
  have hsymm_pderiv : ∀ σ : Fin 4,
      pderivE4 σ (fun q => g4 q α β) p = pderivE4 σ (fun q => g4 q β α) p := by
    intro σ
    unfold pderivE4
    have hev : (fun q => g4 q α β) =ᶠ[nhds p] (fun q => g4 q β α) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact congrFun (congrFun (hlor.symm q hq).eq β) α
    rw [hev.fderiv_eq]
  unfold christoffel4
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hsymm_pderiv σ]
  ring

lemma sum_g4_mul_christoffel4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (τ α β : Fin 4) :
    ∑ ρ : Fin 4, g4 p τ ρ * christoffel4 g4 p ρ α β =
      (1 / 2 : ℝ) *
        (pderivE4 α (fun q => g4 q β τ) p +
         pderivE4 β (fun q => g4 q α τ) p -
         pderivE4 τ (fun q => g4 q α β) p) := by
  have hmul := (g4_mul_inv_of_lorentzian hlor hp).1
  unfold christoffel4
  have h1 :
      (∑ ρ : Fin 4, g4 p τ ρ *
        ((1 / 2 : ℝ) * ∑ σ : Fin 4, (g4 p)⁻¹ ρ σ *
          (pderivE4 α (fun q => g4 q β σ) p +
           pderivE4 β (fun q => g4 q α σ) p -
           pderivE4 σ (fun q => g4 q α β) p))) =
      (1 / 2 : ℝ) * ∑ σ : Fin 4,
        (∑ ρ : Fin 4, g4 p τ ρ * (g4 p)⁻¹ ρ σ) *
          (pderivE4 α (fun q => g4 q β σ) p +
           pderivE4 β (fun q => g4 q α σ) p -
           pderivE4 σ (fun q => g4 q α β) p) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [h1]
  congr 1
  have hdelta : ∀ σ : Fin 4,
      (∑ ρ : Fin 4, g4 p τ ρ * (g4 p)⁻¹ ρ σ) = if τ = σ then 1 else 0 := by
    intro σ
    have h := congrFun (congrFun hmul τ) σ
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hdelta]
  simp

lemma pderivE4_g4_eq_christoffel4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U)
    {p : SpacetimePt4} (hp : p ∈ U) (γ α β : Fin 4) :
    pderivE4 γ (fun q => g4 q α β) p =
      (∑ ρ : Fin 4, g4 p β ρ * christoffel4 g4 p ρ γ α) +
      (∑ ρ : Fin 4, g4 p α ρ * christoffel4 g4 p ρ γ β) := by
  rw [sum_g4_mul_christoffel4 hlor hp β γ α, sum_g4_mul_christoffel4 hlor hp α γ β]
  have hsym : ∀ (μ ν κ : Fin 4),
      pderivE4 μ (fun q => g4 q ν κ) p = pderivE4 μ (fun q => g4 q κ ν) p := by
    intro μ ν κ
    unfold pderivE4
    have hev : (fun q => g4 q ν κ) =ᶠ[nhds p] (fun q => g4 q κ ν) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact congrFun (congrFun (hlor.symm q hq).eq κ) ν
    rw [hev.fderiv_eq]
  rw [hsym γ β α, hsym α γ β, hsym β γ α]
  ring

/-- Lowered `(0, 4)` Riemann curvature tensor `R_{τσαβ}(p) = ∑_ρ g_{τρ}(p) R^ρ_{σαβ}(p)`. -/
def riemannCov4 (g4 : Sym2Field4) (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  ∑ ρ : Fin 4, g4 p τ ρ * riemann4 g4 p ρ σ α β

lemma riemann4_skew_right (g4 : Sym2Field4) (p : SpacetimePt4) (ρ σ α β : Fin 4) :
    riemann4 g4 p ρ σ α β = - riemann4 g4 p ρ σ β α := by
  unfold riemann4
  simp only [Fin.sum_univ_four]
  ring

lemma riemannCov4_skew_right (g4 : Sym2Field4) (p : SpacetimePt4) (τ σ α β : Fin 4) :
    riemannCov4 g4 p τ σ α β = - riemannCov4 g4 p τ σ β α := by
  unfold riemannCov4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [riemann4_skew_right g4 p ρ σ α β]
  ring

lemma riemann4_bianchi_first {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U)
    {p : SpacetimePt4} (hp : p ∈ U) (ρ σ α β : Fin 4) :
    riemann4 g4 p ρ σ α β + riemann4 g4 p ρ α β σ + riemann4 g4 p ρ β σ α = 0 := by
  have hsym_p : ∀ (μ ν κ : Fin 4),
      pderivE4 μ (fun q => christoffel4 g4 q ρ ν κ) p =
        pderivE4 μ (fun q => christoffel4 g4 q ρ κ ν) p := by
    intro μ ν κ
    unfold pderivE4
    have hev : (fun q => christoffel4 g4 q ρ ν κ) =ᶠ[nhds p]
        (fun q => christoffel4 g4 q ρ κ ν) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact christoffel4_symm hU hlor hq ρ ν κ
    rw [hev.fderiv_eq]
  have hsym : ∀ μ ν κ : Fin 4, christoffel4 g4 p μ ν κ = christoffel4 g4 p μ κ ν :=
    fun μ ν κ => christoffel4_symm hU hlor hp μ ν κ
  unfold riemann4
  rw [hsym_p α β σ, hsym_p β σ α, hsym_p σ α β]
  have hq :
      (∑ μ : Fin 4, (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
                     christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ)) +
      (∑ μ : Fin 4, (christoffel4 g4 p ρ β μ * christoffel4 g4 p μ σ α -
                     christoffel4 g4 p ρ σ μ * christoffel4 g4 p μ β α)) +
      (∑ μ : Fin 4, (christoffel4 g4 p ρ σ μ * christoffel4 g4 p μ α β -
                     christoffel4 g4 p ρ α μ * christoffel4 g4 p μ σ β)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [hsym μ β σ, hsym μ σ α, hsym μ α β]
    ring
  linarith

lemma riemannCov4_bianchi_first {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U)
    {p : SpacetimePt4} (hp : p ∈ U) (τ σ α β : Fin 4) :
    riemannCov4 g4 p τ σ α β + riemannCov4 g4 p τ α β σ + riemannCov4 g4 p τ β σ α = 0 := by
  unfold riemannCov4
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  have hb := riemann4_bianchi_first hU hlor hp ρ σ α β
  calc g4 p τ ρ * riemann4 g4 p ρ σ α β + g4 p τ ρ * riemann4 g4 p ρ α β σ +
        g4 p τ ρ * riemann4 g4 p ρ β σ α
      = g4 p τ ρ * (riemann4 g4 p ρ σ α β + riemann4 g4 p ρ α β σ + riemann4 g4 p ρ β σ α) := by
        ring
    _ = 0 := by rw [hb, mul_zero]

lemma riemannCov4_skew_left {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (τ σ α β : Fin 4) :
    riemannCov4 g4 p τ σ α β = - riemannCov4 g4 p σ τ α β := by
  suffices hsum0 : riemannCov4 g4 p τ σ α β + riemannCov4 g4 p σ τ α β = 0 by linarith
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  let g_fn : Fin 4 → Fin 4 → SpacetimePt4 → ℝ := fun μ ν q => g4 q μ ν
  have hdiff_g : ∀ μ ν : Fin 4, DifferentiableAt ℝ (g_fn μ ν) p :=
    fun μ ν => differentiableAt_of_contDiffOn hU (by decide) (hg4 μ ν) hp
  have hdiff_Γ : ∀ ρ μ ν : Fin 4, DifferentiableAt ℝ (fun q => christoffel4 g4 q ρ μ ν) p :=
    fun ρ μ ν => differentiableAt_of_contDiffOn hU (by decide) (hΓ2 ρ μ ν) hp
  let S_fn : Fin 4 → SpacetimePt4 → ℝ := fun γ q =>
    ∑ ρ : Fin 4, (g_fn τ ρ q * christoffel4 g4 q ρ γ σ + g_fn σ ρ q * christoffel4 g4 q ρ γ τ)
  have hS_eq : ∀ γ : Fin 4, S_fn γ =ᶠ[nhds p] pderivE4 γ (g_fn τ σ) := by
    intro γ
    filter_upwards [hU.mem_nhds hp] with q hq
    dsimp [S_fn, g_fn]
    rw [Finset.sum_add_distrib]
    have hmc := pderivE4_g4_eq_christoffel4 hU hlor hq γ τ σ
    linarith
  have hdS_α : pderivE4 α (S_fn β) p = pderivE4 α (pderivE4 β (g_fn τ σ)) p :=
    congrArg (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 α)) (hS_eq β).fderiv_eq
  have hdS_β : pderivE4 β (S_fn α) p = pderivE4 β (pderivE4 α (g_fn τ σ)) p :=
    congrArg (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 β)) (hS_eq α).fderiv_eq
  have hcomm_g :
      pderivE4 α (pderivE4 β (g_fn τ σ)) p =
        pderivE4 β (pderivE4 α (g_fn τ σ)) p :=
    pderivE4_comm (((hg4 τ σ).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hU.mem_nhds hp)) α β
  have hdS_diff : pderivE4 α (S_fn β) p - pderivE4 β (S_fn α) p = 0 := by
    rw [hdS_α, hdS_β, hcomm_g, sub_self]
  have hdS_expand : ∀ (μ γ : Fin 4),
      pderivE4 μ (S_fn γ) p =
        ∑ ρ : Fin 4,
          ((pderivE4 μ (g_fn τ ρ) p * christoffel4 g4 p ρ γ σ +
            g4 p τ ρ * pderivE4 μ (fun q => christoffel4 g4 q ρ γ σ) p) +
           (pderivE4 μ (g_fn σ ρ) p * christoffel4 g4 p ρ γ τ +
            g4 p σ ρ * pderivE4 μ (fun q => christoffel4 g4 q ρ γ τ) p)) := by
    intro μ γ
    change pderivE4 μ (fun q => ∑ ρ : Fin 4,
      (g_fn τ ρ q * christoffel4 g4 q ρ γ σ + g_fn σ ρ q * christoffel4 g4 q ρ γ τ)) p = _
    rw [pderivE4_finset_sum Finset.univ fun ρ _ =>
      ((hdiff_g τ ρ).fun_mul (hdiff_Γ ρ γ σ)).fun_add ((hdiff_g σ ρ).fun_mul (hdiff_Γ ρ γ τ))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderivE4_add ((hdiff_g τ ρ).fun_mul (hdiff_Γ ρ γ σ)) ((hdiff_g σ ρ).fun_mul (hdiff_Γ ρ γ τ)),
      pderivE4_mul (hdiff_g τ ρ) (hdiff_Γ ρ γ σ),
      pderivE4_mul (hdiff_g σ ρ) (hdiff_Γ ρ γ τ)]
  rw [hdS_expand α β, hdS_expand β α] at hdS_diff
  have hgsym : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ :=
    fun μ ν => congrFun (congrFun (hlor.symm p hp).eq ν) μ
  have hquad_cancel :
      (∑ ρ : Fin 4,
        (pderivE4 α (g_fn τ ρ) p * christoffel4 g4 p ρ β σ +
         pderivE4 α (g_fn σ ρ) p * christoffel4 g4 p ρ β τ -
         pderivE4 β (g_fn τ ρ) p * christoffel4 g4 p ρ α σ -
         pderivE4 β (g_fn σ ρ) p * christoffel4 g4 p ρ α τ)) =
      ∑ ρ : Fin 4, ∑ μ : Fin 4,
        (g4 p τ ρ * (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
                     christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ) +
         g4 p σ ρ * (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β τ -
                     christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α τ)) := by
    dsimp only [g_fn]
    simp_rw [pderivE4_g4_eq_christoffel4 hU hlor hp α τ _,
      pderivE4_g4_eq_christoffel4 hU hlor hp α σ _,
      pderivE4_g4_eq_christoffel4 hU hlor hp β τ _,
      pderivE4_g4_eq_christoffel4 hU hlor hp β σ _]
    simp only [Fin.sum_univ_four,
      hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
    ring
  unfold riemannCov4 riemann4
  have hgoal :
      (∑ ρ : Fin 4,
        g4 p τ ρ *
          (pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p -
           pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p +
           ∑ μ : Fin 4,
             (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
              christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ))) +
      (∑ ρ : Fin 4,
        g4 p σ ρ *
          (pderivE4 α (fun q => christoffel4 g4 q ρ β τ) p -
           pderivE4 β (fun q => christoffel4 g4 q ρ α τ) p +
           ∑ μ : Fin 4,
             (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β τ -
              christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α τ))) =
      ((∑ ρ : Fin 4,
          ((pderivE4 α (g_fn τ ρ) p * christoffel4 g4 p ρ β σ +
            g4 p τ ρ * pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p) +
           (pderivE4 α (g_fn σ ρ) p * christoffel4 g4 p ρ β τ +
            g4 p σ ρ * pderivE4 α (fun q => christoffel4 g4 q ρ β τ) p))) -
       (∑ ρ : Fin 4,
          ((pderivE4 β (g_fn τ ρ) p * christoffel4 g4 p ρ α σ +
            g4 p τ ρ * pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p) +
           (pderivE4 β (g_fn σ ρ) p * christoffel4 g4 p ρ α τ +
            g4 p σ ρ * pderivE4 β (fun q => christoffel4 g4 q ρ α τ) p)))) := by
    have h1 :
        (∑ ρ : Fin 4,
          g4 p τ ρ *
            (pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p -
             pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p +
             ∑ μ : Fin 4,
               (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
                christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ))) +
        (∑ ρ : Fin 4,
          g4 p σ ρ *
            (pderivE4 α (fun q => christoffel4 g4 q ρ β τ) p -
             pderivE4 β (fun q => christoffel4 g4 q ρ α τ) p +
             ∑ μ : Fin 4,
               (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β τ -
                christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α τ))) =
        (∑ ρ : Fin 4,
          (g4 p τ ρ * (pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p -
                       pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p) +
           g4 p σ ρ * (pderivE4 α (fun q => christoffel4 g4 q ρ β τ) p -
                       pderivE4 β (fun q => christoffel4 g4 q ρ α τ) p))) +
        (∑ ρ : Fin 4, ∑ μ : Fin 4,
          (g4 p τ ρ * (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
                       christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ) +
           g4 p σ ρ * (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β τ -
                       christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α τ))) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h1, ← hquad_cancel]
    simp only [Fin.sum_univ_four]
    ring
  rw [hgoal, hdS_diff]

lemma riemannCov4_pair_symm {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (τ σ α β : Fin 4) :
    riemannCov4 g4 p τ σ α β = riemannCov4 g4 p α β τ σ := by
  have hb1 := riemannCov4_bianchi_first hU hlor hp τ σ α β
  have hb2 := riemannCov4_bianchi_first hU hlor hp σ α β τ
  have hb3 := riemannCov4_bianchi_first hU hlor hp α β τ σ
  have hb4 := riemannCov4_bianchi_first hU hlor hp β τ σ α
  have hs1 := riemannCov4_skew_left hU hg4 hlor hp τ σ α β
  have hs2 := riemannCov4_skew_left hU hg4 hlor hp τ α β σ
  have hs3 := riemannCov4_skew_left hU hg4 hlor hp τ β σ α
  have hs4 := riemannCov4_skew_left hU hg4 hlor hp σ α β τ
  have hs5 := riemannCov4_skew_left hU hg4 hlor hp σ β τ α
  have hs6 := riemannCov4_skew_left hU hg4 hlor hp α β τ σ
  have hr1 := riemannCov4_skew_right g4 p α τ β σ
  have hr2 := riemannCov4_skew_right g4 p β τ σ α
  have hr3 := riemannCov4_skew_right g4 p σ τ α β
  have hr4 := riemannCov4_skew_right g4 p β σ τ α
  have hr5 := riemannCov4_skew_right g4 p τ α β σ
  have hr6 := riemannCov4_skew_right g4 p α σ β τ
  linarith

/-! #### Polymorphic Gauss–Weingarten slice frame and initial-slice curvature vanishing -/

/-- `4 × 4` adapted frame matrix `E(x)` along an embedded spacelike hypersurface `(ι', n')`:
column `0` is `n'(x)` and column `i.succ` is `∂_i ι'(x)`. -/
def sliceFrame4 (ι' : Vec3 → SpacetimePt4) (n' : Vec3 → Fin 4 → ℝ) (x : Vec3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α B =>
    Fin.cases (n' x α) (fun i => pderiv3 i (fun y => ι' y α) x) B

/-- Function-valued column `E_B : ℝ³ → Fin 4 → ℝ` of `sliceFrame4`. -/
def sliceFrameCol4 (ι' : Vec3 → SpacetimePt4) (n' : Vec3 → Fin 4 → ℝ) (B : Fin 4)
    (y : Vec3) (α : Fin 4) : ℝ :=
  sliceFrame4 ι' n' y α B

/-- Universal `4 × 4` induced block metric `diag(-1, g₀(x))` of `sliceFrame4` on the slice. -/
def sliceBlockMetric4 (g0 : Sym2Field3) (x : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun A B =>
    Fin.cases
      (Fin.cases (-1 : ℝ) (fun _ => 0) B)
      (fun i => Fin.cases (0 : ℝ) (fun j => g0 x i j) B)
      A

/-- Universal `4 × 4` inverse `diag(-1, (g₀(x))⁻¹)` of `sliceBlockMetric4 g0 x`. -/
def sliceBlockMetricInv4 (g0 : Sym2Field3) (x : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun A B =>
    Fin.cases
      (Fin.cases (-1 : ℝ) (fun _ => 0) B)
      (fun i => Fin.cases (0 : ℝ) (fun j => (g0 x)⁻¹ i j) B)
      A

lemma sliceBlockMetric4_mul_inv {g0 : Sym2Field3} (hg0 : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) :
    sliceBlockMetric4 g0 x * sliceBlockMetricInv4 g0 x = 1 ∧
    sliceBlockMetricInv4 g0 x * sliceBlockMetric4 g0 x = 1 := by
  have hpos : (g0 x).PosDef := hg0 x (Set.mem_univ x)
  have hu : IsUnit (g0 x).det := isUnit_iff_ne_zero.mpr (ne_of_gt hpos.det_pos)
  have hm1 : g0 x * (g0 x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g0 x) hu
  have hm2 : (g0 x)⁻¹ * g0 x = 1 := Matrix.nonsing_inv_mul (g0 x) hu
  constructor
  · ext A B
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) A <;> refine Fin.cases ?_ (fun j => ?_) B
    · simp [sliceBlockMetric4, sliceBlockMetricInv4]
    · simp [sliceBlockMetric4, sliceBlockMetricInv4, (Fin.succ_ne_zero j).symm]
    · simp [sliceBlockMetric4, sliceBlockMetricInv4, Fin.succ_ne_zero]
    · simp only [sliceBlockMetric4, sliceBlockMetricInv4, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, zero_mul, zero_add]
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using congrFun (congrFun hm1 i) j
  · ext A B
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) A <;> refine Fin.cases ?_ (fun j => ?_) B
    · simp [sliceBlockMetric4, sliceBlockMetricInv4]
    · simp [sliceBlockMetric4, sliceBlockMetricInv4, (Fin.succ_ne_zero j).symm]
    · simp [sliceBlockMetric4, sliceBlockMetricInv4, Fin.succ_ne_zero]
    · simp only [sliceBlockMetric4, sliceBlockMetricInv4, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, zero_mul, zero_add]
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using congrFun (congrFun hm2 i) j

lemma sliceFrame4_gram_and_inv {g' : Sym2Field4} {U' : Set SpacetimePt4}
    {T' : SpacetimePt4 → Fin 4 → ℝ} {ι' : Vec3 → SpacetimePt4} {n' : Vec3 → Fin 4 → ℝ}
    {g0 k0 : Sym2Field3}
    (hlor : IsLorentzianMetric4 g' U')
    (hg0 : IsRiemannianMetric3 g0 Set.univ)
    (hind : InducesCauchyData4 g' U' T' ι' n' g0 k0) (x : Vec3) :
    (sliceFrame4 ι' n' x)ᵀ * g' (ι' x) * sliceFrame4 ι' n' x = sliceBlockMetric4 g0 x ∧
    IsUnit (sliceFrame4 ι' n' x).det ∧
    (g' (ι' x))⁻¹ =
      sliceFrame4 ι' n' x * sliceBlockMetricInv4 g0 x * (sliceFrame4 ι' n' x)ᵀ := by
  let E := sliceFrame4 ι' n' x
  let G := sliceBlockMetric4 g0 x
  let Ginv := sliceBlockMetricInv4 g0 x
  have hxU : ι' x ∈ U' := hind.mapsTo x
  have hgsym := hlor.symm (ι' x) hxU
  have hgram : Eᵀ * g' (ι' x) * E = G := by
    ext A B
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hsum_swap :
        (∑ β : Fin 4, (∑ α : Fin 4, E α A * g' (ι' x) α β) * E β B) =
        ∑ α : Fin 4, ∑ β : Fin 4, g' (ι' x) α β * E α A * E β B := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsum_swap]
    refine Fin.cases ?_ (fun i => ?_) A <;> refine Fin.cases ?_ (fun j => ?_) B
    · dsimp [E, G, sliceFrame4, sliceBlockMetric4]
      have hu := hind.unit_timelike_n x
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum] at hu
      rw [← hu]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    · dsimp [E, G, sliceFrame4, sliceBlockMetric4]
      exact hind.normal_to_slice x j
    · dsimp [E, G, sliceFrame4, sliceBlockMetric4]
      rw [Finset.sum_comm]
      have hn := hind.normal_to_slice x i
      rw [← hn]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      have hs : g' (ι' x) β α = g' (ι' x) α β := congrFun (congrFun hgsym.eq α) β
      rw [hs]; ring
    · dsimp [E, G, sliceFrame4, sliceBlockMetric4]
      exact hind.induced_metric x i j
  have hGG := sliceBlockMetric4_mul_inv hg0 x
  have hG_det_ne : G.det ≠ 0 := by
    have h1 : G.det * Ginv.det = 1 := by
      rw [← Matrix.det_mul, hGG.1, Matrix.det_one]
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hE_unit : IsUnit E.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hd : (Eᵀ * g' (ι' x) * E).det = 0 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
      ring
    rw [hgram] at hd
    exact hG_det_ne hd
  refine ⟨hgram, hE_unit, ?_⟩
  have hright : g' (ι' x) * (E * Ginv * Eᵀ) = 1 := by
    have hEt_unit : IsUnit Eᵀ.det := by rwa [Matrix.det_transpose]
    have hEt_inv : (Eᵀ)⁻¹ * Eᵀ = 1 := Matrix.nonsing_inv_mul Eᵀ hEt_unit
    have h1 : Eᵀ * (g' (ι' x) * (E * Ginv * Eᵀ)) = Eᵀ := by
      calc Eᵀ * (g' (ι' x) * (E * Ginv * Eᵀ))
          = ((Eᵀ * g' (ι' x) * E) * Ginv) * Eᵀ := by simp only [Matrix.mul_assoc]
        _ = (G * Ginv) * Eᵀ := by rw [hgram]
        _ = 1 * Eᵀ := by rw [hGG.1]
        _ = Eᵀ := Matrix.one_mul Eᵀ
    calc g' (ι' x) * (E * Ginv * Eᵀ)
        = ((Eᵀ)⁻¹ * Eᵀ) * (g' (ι' x) * (E * Ginv * Eᵀ)) := by rw [hEt_inv, Matrix.one_mul]
      _ = (Eᵀ)⁻¹ * (Eᵀ * (g' (ι' x) * (E * Ginv * Eᵀ))) := by simp only [Matrix.mul_assoc]
      _ = (Eᵀ)⁻¹ * Eᵀ := by rw [h1]
      _ = 1 := hEt_inv
  have hg_inv := (g4_mul_inv_of_lorentzian hlor hxU).2.1
  calc (g' (ι' x))⁻¹
      = (g' (ι' x))⁻¹ * (g' (ι' x) * (E * Ginv * Eᵀ)) := by rw [hright, Matrix.mul_one]
    _ = ((g' (ι' x))⁻¹ * g' (ι' x)) * (E * Ginv * Eᵀ) := by simp only [Matrix.mul_assoc]
    _ = E * Ginv * Eᵀ := by rw [hg_inv, Matrix.one_mul]

/-- Ambient covariant derivative `∇^{(4)}_{∂_a ι'} V` of an ambient vector field `V : ℝ³ → ℝ⁴`
along an embedded slice `ι' : ℝ³ → U'`. -/
def sliceCov4 (g' : Sym2Field4) (ι' : Vec3 → SpacetimePt4) (a : Fin 3)
    (V : Vec3 → Fin 4 → ℝ) (x : Vec3) (α : Fin 4) : ℝ :=
  pderiv3 a (fun y => V y α) x +
    ∑ γ : Fin 4, ∑ δ : Fin 4,
      christoffel4 g' (ι' x) α γ δ * pderiv3 a (fun y => ι' y γ) x * V x δ

/-- Universal Gauss–Weingarten coefficient `W(g₀, k₀, x, a, B, D)` expressing `∇^{(4)}_{∂_a ι'} E_B`
purely in terms of `(g₀, (g₀)⁻¹, ∂g₀, k₀)`. -/
def sliceGW4 (g0 k0 : Sym2Field3) (x : Vec3) (a : Fin 3) (B D : Fin 4) : ℝ :=
  ∑ C : Fin 4, sliceBlockMetricInv4 g0 x D C *
    Fin.cases
      (Fin.cases (0 : ℝ) (fun l => k0 x a l) C)
      (fun j =>
        Fin.cases (- k0 x a j)
          (fun l => (1 / 2 : ℝ) *
            (pderiv3 a (fun y => g0 y j l) x +
             pderiv3 j (fun y => g0 y a l) x -
             pderiv3 l (fun y => g0 y a j) x))
          C)
      B

lemma pderiv3_inner_along_slice {g' : Sym2Field4} {U' : Set SpacetimePt4}
    (hU : IsOpen U') (hg' : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g' p α β) U')
    (hlor : IsLorentzianMetric4 g' U')
    {ι' : Vec3 → SpacetimePt4} (hmaps : ∀ y : Vec3, ι' y ∈ U') (hι : ContDiff ℝ 3 ι')
    {V W : Vec3 → Fin 4 → ℝ} {x : Vec3}
    (hV : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => V y α) x)
    (hW : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => W y α) x) (a : Fin 3) :
    pderiv3 a (fun y => ∑ α : Fin 4, ∑ β : Fin 4, g' (ι' y) α β * V y α * W y β) x =
      (∑ α : Fin 4, ∑ β : Fin 4, g' (ι' x) α β * sliceCov4 g' ι' a V x α * W x β) +
      (∑ α : Fin 4, ∑ β : Fin 4, g' (ι' x) α β * V x α * sliceCov4 g' ι' a W x β) := by
  have hxU : ι' x ∈ U' := hmaps x
  have hι_diff : DifferentiableAt ℝ ι' x :=
    ((hι.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero) x
  have hg_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun p => g' p α β) (ι' x) :=
    fun α β => differentiableAt_of_contDiffOn hU (by decide) (hg' α β) hxU
  let gι : Fin 4 → Fin 4 → Vec3 → ℝ := fun α β y => g' (ι' y) α β
  have hgι_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (gι α β) x :=
    fun α β => (hg_diff α β).comp x hι_diff
  change pderiv3 a (fun y => ∑ α : Fin 4, ∑ β : Fin 4, (gι α β y * V y α) * W y β) x = _
  rw [pderiv3_finset_sum Finset.univ fun α _ =>
    DifferentiableAt.fun_sum fun β _ => ((hgι_diff α β).fun_mul (hV α)).fun_mul (hW β)]
  have hlhs :
      (∑ α : Fin 4, pderiv3 a (fun y => ∑ β : Fin 4, (gι α β y * V y α) * W y β) x) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        ((pderiv3 a (gι α β) x * V x α * W x β) +
         (g' (ι' x) α β * pderiv3 a (fun y => V y α) x * W x β) +
         (g' (ι' x) α β * V x α * pderiv3 a (fun y => W y β) x)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv3_finset_sum Finset.univ fun β _ => ((hgι_diff α β).fun_mul (hV α)).fun_mul (hW β)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv3_mul_br4 ((hgι_diff α β).fun_mul (hV α)) (hW β), pderiv3_mul_br4 (hgι_diff α β) (hV α)]
    dsimp [gι]
    ring
  rw [hlhs]
  have hchain : ∀ α β : Fin 4,
      pderiv3 a (gι α β) x =
        ∑ γ : Fin 4,
          ((∑ ρ : Fin 4, g' (ι' x) β ρ * christoffel4 g' (ι' x) ρ γ α) +
           (∑ ρ : Fin 4, g' (ι' x) α ρ * christoffel4 g' (ι' x) ρ γ β)) *
            pderiv3 a (fun y => ι' y γ) x := by
    intro α β
    dsimp [gι]
    rw [pderiv3_comp_spacetime4 (hg_diff α β) hι_diff a]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [pderivE4_g4_eq_christoffel4 hU hlor hxU γ α β]
  simp_rw [hchain]
  unfold sliceCov4
  have hgsym : ∀ μ ν : Fin 4, g' (ι' x) μ ν = g' (ι' x) ν μ :=
    fun μ ν => congrFun (congrFun (hlor.symm (ι' x) hxU).eq ν) μ
  simp only [Fin.sum_univ_four,
    hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
  ring

/-- **Polymorphic Gauss–Weingarten Formula**:
Along any embedded slice `(ι', n')` inducing `(g₀, k₀)` in `(U', g')`, the ambient covariant
derivatives `∇^{(4)}_{∂_a ι'} E'_B` of the adapted frame `E'` are given by the universal
`(g₀, k₀)`-determined matrix `sliceGW4 g0 k0`. -/
lemma sliceCov4_sliceFrame4_eq_sliceGW4 {g' : Sym2Field4} {U' : Set SpacetimePt4}
    {T' : SpacetimePt4 → Fin 4 → ℝ} {ι' : Vec3 → SpacetimePt4} {n' : Vec3 → Fin 4 → ℝ}
    {g0 k0 : Sym2Field3}
    (hU : IsOpen U') (hg' : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g' p α β) U')
    (hlor : IsLorentzianMetric4 g' U') (hg0 : IsRiemannianMetric3 g0 Set.univ)
    (hind : InducesCauchyData4 g' U' T' ι' n' g0 k0)
    (x : Vec3) (a : Fin 3) (B : Fin 4) (ρ : Fin 4) :
    sliceCov4 g' ι' a (sliceFrameCol4 ι' n' B) x ρ =
      ∑ D : Fin 4, sliceGW4 g0 k0 x a B D * sliceFrame4 ι' n' x ρ D := by
  have hxU : ι' x ∈ U' := hind.mapsTo x
  have hgsym : ∀ μ ν : Fin 4, g' (ι' x) μ ν = g' (ι' x) ν μ :=
    fun μ ν => congrFun (congrFun (hlor.symm (ι' x) hxU).eq ν) μ
  have hι_coord : ∀ α : Fin 4, ContDiff ℝ 3 (fun y => ι' y α) := fun α =>
    ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hind.contDiff_ι
  have hE_cd2 : ∀ C α : Fin 4, ContDiff ℝ 2 (fun y => sliceFrameCol4 ι' n' C y α) := by
    intro C α
    refine Fin.cases ?_ (fun i => ?_) C
    · simpa [sliceFrameCol4, sliceFrame4] using hind.contDiff_n α
    · simpa [sliceFrameCol4, sliceFrame4] using contDiff_pderiv3_br4 (n := 2) (hι_coord α) i
  have hE_diff : ∀ C α : Fin 4, ∀ z : Vec3,
      DifferentiableAt ℝ (fun y => sliceFrameCol4 ι' n' C y α) z :=
    fun C α z => ((hE_cd2 C α).of_le (by norm_num)).differentiable one_ne_zero z
  have hcov_tang_symm : ∀ (b j : Fin 3) (α : Fin 4),
      sliceCov4 g' ι' b (sliceFrameCol4 ι' n' j.succ) x α =
        sliceCov4 g' ι' j (sliceFrameCol4 ι' n' b.succ) x α := by
    intro b j α
    unfold sliceCov4 sliceFrameCol4
    dsimp [sliceFrame4]
    have hcomm := pderiv3_comm_br4 (x := x) ((hι_coord α).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) b j
    rw [hcomm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [christoffel4_symm hU hlor hxU α δ γ]
    ring
  let innerVal : Fin 4 → ℝ := fun C' =>
    Fin.cases
      (Fin.cases (0 : ℝ) (fun l => k0 x a l) C')
      (fun j =>
        Fin.cases (- k0 x a j)
          (fun l => (1 / 2 : ℝ) *
            (pderiv3 a (fun y => g0 y j l) x +
             pderiv3 j (fun y => g0 y a l) x -
             pderiv3 l (fun y => g0 y a j) x))
          C')
      B
  have hinner : ∀ C' : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4,
        g' (ι' x) α β * sliceCov4 g' ι' a (sliceFrameCol4 ι' n' B) x α *
          sliceFrameCol4 ι' n' C' x β) = innerVal C' := by
    intro C'
    dsimp [innerVal]
    refine Fin.cases ?_ (fun j => ?_) B <;> refine Fin.cases ?_ (fun l => ?_) C'
    · have hconst : (fun y : Vec3 =>
          ∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' y) α β * sliceFrameCol4 ι' n' 0 y α * sliceFrameCol4 ι' n' 0 y β) =
          fun _ => (-1 : ℝ) := by
        ext y
        dsimp [sliceFrameCol4, sliceFrame4]
        have hu := hind.unit_timelike_n y
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum] at hu
        rw [← hu]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      have hd := pderiv3_inner_along_slice hU hg' hlor hind.mapsTo hind.contDiff_ι
        (fun α => hE_diff 0 α x) (fun α => hE_diff 0 α x) a
      rw [hconst] at hd
      have hd0 : pderiv3 a (fun _ : Vec3 => (-1 : ℝ)) x = 0 := by
        simp [pderiv3, fderiv_const_apply]
      rw [hd0] at hd
      have hsym_pair :
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceFrameCol4 ι' n' 0 x α *
              sliceCov4 g' ι' a (sliceFrameCol4 ι' n' 0) x β) =
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceCov4 g' ι' a (sliceFrameCol4 ι' n' 0) x α *
              sliceFrameCol4 ι' n' 0 x β) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hgsym β α]; ring
      rw [hsym_pair] at hd
      dsimp
      linarith
    · simpa [sliceFrameCol4, sliceFrame4, sliceCov4] using hind.second_fundamental x a l
    · have hconst : (fun y : Vec3 =>
          ∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' y) α β * sliceFrameCol4 ι' n' 0 y α * sliceFrameCol4 ι' n' j.succ y β) =
          fun _ => (0 : ℝ) := by
        ext y
        simpa [sliceFrameCol4, sliceFrame4] using hind.normal_to_slice y j
      have hd := pderiv3_inner_along_slice hU hg' hlor hind.mapsTo hind.contDiff_ι
        (fun α => hE_diff 0 α x) (fun α => hE_diff j.succ α x) a
      rw [hconst] at hd
      have hd0 : pderiv3 a (fun _ : Vec3 => (0 : ℝ)) x = 0 := by
        simp [pderiv3, fderiv_const_apply]
      rw [hd0] at hd
      have hk_aj :
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceCov4 g' ι' a (sliceFrameCol4 ι' n' 0) x α *
              sliceFrameCol4 ι' n' j.succ x β) = k0 x a j := by
        simpa [sliceFrameCol4, sliceFrame4, sliceCov4] using hind.second_fundamental x a j
      have hsym_pair :
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceFrameCol4 ι' n' 0 x α *
              sliceCov4 g' ι' a (sliceFrameCol4 ι' n' j.succ) x β) =
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceCov4 g' ι' a (sliceFrameCol4 ι' n' j.succ) x α *
              sliceFrameCol4 ι' n' 0 x β) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hgsym β α]; ring
      rw [hk_aj, hsym_pair] at hd
      dsimp
      linarith
    · have hmetric_fn : ∀ p q : Fin 3,
          (fun y : Vec3 =>
            ∑ α : Fin 4, ∑ β : Fin 4,
              g' (ι' y) α β * sliceFrameCol4 ι' n' p.succ y α * sliceFrameCol4 ι' n' q.succ y β) =
          (fun y : Vec3 => g0 y p q) := by
        intro p q
        ext y
        simpa [sliceFrameCol4, sliceFrame4] using hind.induced_metric y p q
      have hd_ajl := pderiv3_inner_along_slice hU hg' hlor hind.mapsTo hind.contDiff_ι
        (fun α => hE_diff j.succ α x) (fun α => hE_diff l.succ α x) a
      have hd_jal := pderiv3_inner_along_slice hU hg' hlor hind.mapsTo hind.contDiff_ι
        (fun α => hE_diff a.succ α x) (fun α => hE_diff l.succ α x) j
      have hd_laj := pderiv3_inner_along_slice hU hg' hlor hind.mapsTo hind.contDiff_ι
        (fun α => hE_diff a.succ α x) (fun α => hE_diff j.succ α x) l
      rw [hmetric_fn j l] at hd_ajl
      rw [hmetric_fn a l] at hd_jal
      rw [hmetric_fn a j] at hd_laj
      have hip_sym : ∀ (u v w : Fin 3),
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceFrameCol4 ι' n' u.succ x α *
              sliceCov4 g' ι' v (sliceFrameCol4 ι' n' w.succ) x β) =
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceCov4 g' ι' w (sliceFrameCol4 ι' n' v.succ) x α *
              sliceFrameCol4 ι' n' u.succ x β) := by
        intro u v w
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hgsym β α, hcov_tang_symm v w α]
        ring
      have hcov_ja :
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceCov4 g' ι' j (sliceFrameCol4 ι' n' a.succ) x α *
              sliceFrameCol4 ι' n' l.succ x β) =
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceCov4 g' ι' a (sliceFrameCol4 ι' n' j.succ) x α *
              sliceFrameCol4 ι' n' l.succ x β) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hcov_tang_symm j a α]
      have hcov_jl :
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceCov4 g' ι' j (sliceFrameCol4 ι' n' l.succ) x α *
              sliceFrameCol4 ι' n' a.succ x β) =
          (∑ α : Fin 4, ∑ β : Fin 4,
            g' (ι' x) α β * sliceCov4 g' ι' l (sliceFrameCol4 ι' n' j.succ) x α *
              sliceFrameCol4 ι' n' a.succ x β) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hcov_tang_symm j l α]
      rw [hip_sym j a l] at hd_ajl
      rw [hip_sym a j l, hcov_ja] at hd_jal
      rw [hip_sym a l j, hcov_jl] at hd_laj
      dsimp
      linarith
  obtain ⟨_, _, hginv⟩ := sliceFrame4_gram_and_inv hlor hg0 hind x
  have hId := (g4_mul_inv_of_lorentzian hlor hxU).2.1
  let v_cov : Fin 4 → ℝ := fun α => sliceCov4 g' ι' a (sliceFrameCol4 ι' n' B) x α
  have hv_recover : v_cov ρ = ∑ α : Fin 4, ∑ β : Fin 4, (g' (ι' x))⁻¹ ρ β * g' (ι' x) α β * v_cov α := by
    have h1 :
        (∑ α : Fin 4, ∑ β : Fin 4, (g' (ι' x))⁻¹ ρ β * g' (ι' x) α β * v_cov α) =
        ∑ α : Fin 4, (∑ β : Fin 4, (g' (ι' x))⁻¹ ρ β * g' (ι' x) β α) * v_cov α := by
      simp only [Fin.sum_univ_four,
        hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
      ring
    rw [h1]
    have hdelta : ∀ α : Fin 4,
        (∑ β : Fin 4, (g' (ι' x))⁻¹ ρ β * g' (ι' x) β α) = if ρ = α then 1 else 0 :=
      fun α => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId ρ) α
    simp_rw [hdelta]
    simp
  change v_cov ρ = _
  rw [hv_recover, hginv]
  have hrearr :
      (∑ α : Fin 4, ∑ β : Fin 4,
        (sliceFrame4 ι' n' x * sliceBlockMetricInv4 g0 x * (sliceFrame4 ι' n' x)ᵀ) ρ β *
          g' (ι' x) α β * v_cov α) =
      ∑ D : Fin 4,
        (∑ C : Fin 4, sliceBlockMetricInv4 g0 x D C *
          (∑ α : Fin 4, ∑ β : Fin 4, g' (ι' x) α β * v_cov α * sliceFrameCol4 ι' n' C x β)) *
        sliceFrame4 ι' n' x ρ D := by
    let Em : Fin 4 → Fin 4 → ℝ := fun μ ν => sliceFrame4 ι' n' x μ ν
    let Gm : Fin 4 → Fin 4 → ℝ := fun A' B' => sliceBlockMetricInv4 g0 x A' B'
    let gm : Fin 4 → Fin 4 → ℝ := fun α' β' => g' (ι' x) α' β'
    have hmat_exp : ∀ β : Fin 4,
        (sliceFrame4 ι' n' x * sliceBlockMetricInv4 g0 x * (sliceFrame4 ι' n' x)ᵀ) ρ β =
          ∑ C : Fin 4, (∑ D : Fin 4, Em ρ D * Gm D C) * Em β C := by
      intro β
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Em, Gm]
    simp_rw [hmat_exp]
    change (∑ α : Fin 4, ∑ β : Fin 4,
        (∑ C : Fin 4, (∑ D : Fin 4, Em ρ D * Gm D C) * Em β C) * gm α β * v_cov α) =
      ∑ D : Fin 4,
        (∑ C : Fin 4, Gm D C * (∑ α : Fin 4, ∑ β : Fin 4, gm α β * v_cov α * Em β C)) * Em ρ D
    simp only [Fin.sum_univ_four]
    ring
  rw [hrearr]
  refine Finset.sum_congr rfl fun D _ => ?_
  congr 1
  unfold sliceGW4
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [hinner C]

/-- Commutator `[∇^{(4)}_{∂_a ι'}, ∇^{(4)}_{∂_b ι'}] V` of ambient slice covariant derivatives
equals `Rm^{(4)}(∂_a ι', ∂_b ι') V`. -/
lemma sliceCov4_comm_eq_riemann4 {g' : Sym2Field4} {U' : Set SpacetimePt4}
    (hU : IsOpen U') (hg' : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g' p α β) U')
    (hlor : IsLorentzianMetric4 g' U')
    {ι' : Vec3 → SpacetimePt4} (hmaps : ∀ y : Vec3, ι' y ∈ U') (hι : ContDiff ℝ 3 ι')
    {V : Vec3 → Fin 4 → ℝ} (hV : ∀ α : Fin 4, ContDiff ℝ 2 (fun y => V y α))
    (x : Vec3) (a b : Fin 3) (ρ : Fin 4) :
    sliceCov4 g' ι' a (sliceCov4 g' ι' b V) x ρ -
      sliceCov4 g' ι' b (sliceCov4 g' ι' a V) x ρ =
      ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        riemann4 g' (ι' x) ρ σ α β * V x σ *
          pderiv3 a (fun y => ι' y α) x * pderiv3 b (fun y => ι' y β) x := by
  have hxU : ι' x ∈ U' := hmaps x
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg' hlor).1
  have hι_diff : DifferentiableAt ℝ ι' x :=
    ((hι.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero) x
  have hι_coord3 : ∀ α : Fin 4, ContDiff ℝ 3 (fun y => ι' y α) := fun α =>
    ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hι
  have hdι_cd2 : ∀ (c : Fin 3) (α : Fin 4), ContDiff ℝ 2 (pderiv3 c (fun y => ι' y α)) :=
    fun c α => contDiff_pderiv3_br4 (n := 2) (hι_coord3 α) c
  have hdι_diff : ∀ (c : Fin 3) (α : Fin 4), DifferentiableAt ℝ (pderiv3 c (fun y => ι' y α)) x :=
    fun c α => ((hdι_cd2 c α).of_le (by norm_num)).differentiable one_ne_zero x
  have hV_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => V y α) x :=
    fun α => ((hV α).of_le (by norm_num)).differentiable one_ne_zero x
  have hΓ_diff_p : ∀ μ γ δ : Fin 4,
      DifferentiableAt ℝ (fun p => christoffel4 g' p μ γ δ) (ι' x) :=
    fun μ γ δ => differentiableAt_of_contDiffOn hU (by decide) (hΓ2 μ γ δ) hxU
  let Γι : Fin 4 → Fin 4 → Fin 4 → Vec3 → ℝ := fun μ γ δ y => christoffel4 g' (ι' y) μ γ δ
  have hΓι_diff : ∀ μ γ δ : Fin 4, DifferentiableAt ℝ (Γι μ γ δ) x :=
    fun μ γ δ => (hΓ_diff_p μ γ δ).comp x hι_diff
  have hexpand : ∀ (c d : Fin 3),
      sliceCov4 g' ι' c (sliceCov4 g' ι' d V) x ρ =
        pderiv3 c (pderiv3 d (fun y => V y ρ)) x +
        (∑ γ : Fin 4, ∑ δ : Fin 4,
          ((∑ α : Fin 4, pderivE4 α (fun p => christoffel4 g' p ρ γ δ) (ι' x) *
              pderiv3 c (fun y => ι' y α) x) *
            pderiv3 d (fun y => ι' y γ) x * V x δ +
           christoffel4 g' (ι' x) ρ γ δ *
            pderiv3 c (pderiv3 d (fun y => ι' y γ)) x * V x δ +
           christoffel4 g' (ι' x) ρ γ δ *
            pderiv3 d (fun y => ι' y γ) x * pderiv3 c (fun y => V y δ) x)) +
        ∑ α : Fin 4, ∑ μ : Fin 4,
          christoffel4 g' (ι' x) ρ α μ * pderiv3 c (fun y => ι' y α) x *
            (pderiv3 d (fun y => V y μ) x +
              ∑ β : Fin 4, ∑ σ : Fin 4,
                christoffel4 g' (ι' x) μ β σ * pderiv3 d (fun y => ι' y β) x * V x σ) := by
    intro c d
    unfold sliceCov4
    change pderiv3 c (fun y => pderiv3 d (fun z => V z ρ) y +
      ∑ γ : Fin 4, ∑ δ : Fin 4, (Γι ρ γ δ y * pderiv3 d (fun z => ι' z γ) y) * V y δ) x + _ = _
    have hsum_diff : DifferentiableAt ℝ
        (fun y => ∑ γ : Fin 4, ∑ δ : Fin 4,
          (Γι ρ γ δ y * pderiv3 d (fun z => ι' z γ) y) * V y δ) x :=
      DifferentiableAt.fun_sum fun γ _ => DifferentiableAt.fun_sum fun δ _ =>
        ((hΓι_diff ρ γ δ).fun_mul (hdι_diff d γ)).fun_mul (hV_diff δ)
    have hdV_diff : DifferentiableAt ℝ (pderiv3 d (fun y => V y ρ)) x :=
      (contDiff_pderiv3_br4 (n := 1) (hV ρ) d).differentiable one_ne_zero x
    rw [pderiv3_add_br4 hdV_diff hsum_diff c]
    congr 1
    congr 1
    rw [pderiv3_finset_sum Finset.univ fun γ _ => DifferentiableAt.fun_sum fun δ _ =>
      ((hΓι_diff ρ γ δ).fun_mul (hdι_diff d γ)).fun_mul (hV_diff δ)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [pderiv3_finset_sum Finset.univ fun δ _ =>
      ((hΓι_diff ρ γ δ).fun_mul (hdι_diff d γ)).fun_mul (hV_diff δ)]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [pderiv3_mul_br4 ((hΓι_diff ρ γ δ).fun_mul (hdι_diff d γ)) (hV_diff δ),
      pderiv3_mul_br4 (hΓι_diff ρ γ δ) (hdι_diff d γ)]
    dsimp [Γι]
    rw [pderiv3_comp_spacetime4 (hΓ_diff_p ρ γ δ) hι_diff c]
    ring
  rw [hexpand a b, hexpand b a, pderiv3_comm_br4 (x := x) (hV ρ) a b]
  have hcomm_ι : ∀ γ : Fin 4,
      pderiv3 a (pderiv3 b (fun y => ι' y γ)) x =
        pderiv3 b (pderiv3 a (fun y => ι' y γ)) x :=
    fun γ => pderiv3_comm_br4 (x := x) ((hι_coord3 γ).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) a b
  simp_rw [hcomm_ι]
  -- Cancel the symmetric `Γ * ∂ι * ∂V` cross sums and assemble `riemann4` via `Finset.sum`
  have hcross_eq :
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        christoffel4 g' (ι' x) ρ γ δ * pderiv3 b (fun y => ι' y γ) x *
          pderiv3 a (fun y => V y δ) x) +
      (∑ α : Fin 4, ∑ μ : Fin 4,
        christoffel4 g' (ι' x) ρ α μ * pderiv3 a (fun y => ι' y α) x *
          pderiv3 b (fun y => V y μ) x) =
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        christoffel4 g' (ι' x) ρ γ δ * pderiv3 a (fun y => ι' y γ) x *
          pderiv3 b (fun y => V y δ) x) +
      (∑ α : Fin 4, ∑ μ : Fin 4,
        christoffel4 g' (ι' x) ρ α μ * pderiv3 b (fun y => ι' y α) x *
          pderiv3 a (fun y => V y μ) x) := by
    rw [add_comm]
  have hdΓ_part : ∀ (c d : Fin 3),
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        (∑ α : Fin 4, pderivE4 α (fun p => christoffel4 g' p ρ γ δ) (ι' x) *
          pderiv3 c (fun y => ι' y α) x) *
        pderiv3 d (fun y => ι' y γ) x * V x δ) =
      ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        pderivE4 α (fun p => christoffel4 g' p ρ β σ) (ι' x) * V x σ *
          pderiv3 c (fun y => ι' y α) x * pderiv3 d (fun y => ι' y β) x := by
    intro c d
    calc (∑ β : Fin 4, ∑ σ : Fin 4,
            (∑ α : Fin 4, pderivE4 α (fun p => christoffel4 g' p ρ β σ) (ι' x) *
              pderiv3 c (fun y => ι' y α) x) *
            pderiv3 d (fun y => ι' y β) x * V x σ)
        = ∑ σ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4,
            pderivE4 α (fun p => christoffel4 g' p ρ β σ) (ι' x) * V x σ *
              pderiv3 c (fun y => ι' y α) x * pderiv3 d (fun y => ι' y β) x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun β _ => ?_
            simp_rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun α _ => by ring
      _ = _ := Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  have hΓΓ_part : ∀ (c d : Fin 3),
      (∑ α : Fin 4, ∑ μ : Fin 4,
        christoffel4 g' (ι' x) ρ α μ * pderiv3 c (fun y => ι' y α) x *
          (pderiv3 d (fun y => V y μ) x +
            ∑ β : Fin 4, ∑ σ : Fin 4,
              christoffel4 g' (ι' x) μ β σ * pderiv3 d (fun y => ι' y β) x * V x σ)) =
      (∑ α : Fin 4, ∑ μ : Fin 4,
        christoffel4 g' (ι' x) ρ α μ * pderiv3 c (fun y => ι' y α) x *
          pderiv3 d (fun y => V y μ) x) +
      ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ α μ * christoffel4 g' (ι' x) μ β σ) *
          V x σ * pderiv3 c (fun y => ι' y α) x * pderiv3 d (fun y => ι' y β) x := by
    intro c d
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    calc (∑ α : Fin 4, ∑ μ : Fin 4,
            christoffel4 g' (ι' x) ρ α μ * pderiv3 c (fun y => ι' y α) x *
              ∑ β : Fin 4, ∑ σ : Fin 4,
                christoffel4 g' (ι' x) μ β σ * pderiv3 d (fun y => ι' y β) x * V x σ)
        = ∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4,
            (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ α μ * christoffel4 g' (ι' x) μ β σ) *
              V x σ * pderiv3 c (fun y => ι' y α) x * pderiv3 d (fun y => ι' y β) x := by
            refine Finset.sum_congr rfl fun α _ => ?_
            calc (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ α μ * pderiv3 c (fun y => ι' y α) x *
                    ∑ β : Fin 4, ∑ σ : Fin 4,
                      christoffel4 g' (ι' x) μ β σ * pderiv3 d (fun y => ι' y β) x * V x σ)
                = ∑ β : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
                    christoffel4 g' (ι' x) ρ α μ * christoffel4 g' (ι' x) μ β σ *
                      V x σ * pderiv3 c (fun y => ι' y α) x * pderiv3 d (fun y => ι' y β) x := by
                    simp_rw [Finset.mul_sum]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ =>
                      Finset.sum_congr rfl fun σ _ => by ring
              _ = ∑ σ : Fin 4, ∑ β : Fin 4,
                    (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ α μ * christoffel4 g' (ι' x) μ β σ) *
                      V x σ * pderiv3 c (fun y => ι' y α) x * pderiv3 d (fun y => ι' y β) x := by
                    trans (∑ β : Fin 4, ∑ σ : Fin 4,
                      (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ α μ * christoffel4 g' (ι' x) μ β σ) *
                        V x σ * pderiv3 c (fun y => ι' y α) x * pderiv3 d (fun y => ι' y β) x)
                    · refine Finset.sum_congr rfl fun β _ => ?_
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun σ _ => ?_
                      simp_rw [Finset.sum_mul]
                    · exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp_rw [Finset.sum_add_distrib]
  rw [hdΓ_part a b, hdΓ_part b a, hΓΓ_part a b, hΓΓ_part b a]
  have hswap_ba1 :
      (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        pderivE4 α (fun p => christoffel4 g' p ρ β σ) (ι' x) * V x σ *
          pderiv3 b (fun y => ι' y α) x * pderiv3 a (fun y => ι' y β) x) =
      ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        pderivE4 β (fun p => christoffel4 g' p ρ α σ) (ι' x) * V x σ *
          pderiv3 a (fun y => ι' y α) x * pderiv3 b (fun y => ι' y β) x := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hswap_ba2 :
      (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ α μ * christoffel4 g' (ι' x) μ β σ) *
          V x σ * pderiv3 b (fun y => ι' y α) x * pderiv3 a (fun y => ι' y β) x) =
      ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ β μ * christoffel4 g' (ι' x) μ α σ) *
          V x σ * pderiv3 a (fun y => ι' y α) x * pderiv3 b (fun y => ι' y β) x := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hswap_ba1, hswap_ba2]
  have hrhs_split :
      (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        riemann4 g' (ι' x) ρ σ α β * V x σ *
          pderiv3 a (fun y => ι' y α) x * pderiv3 b (fun y => ι' y β) x) =
      (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        pderivE4 α (fun p => christoffel4 g' p ρ β σ) (ι' x) * V x σ *
          pderiv3 a (fun y => ι' y α) x * pderiv3 b (fun y => ι' y β) x) -
      (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        pderivE4 β (fun p => christoffel4 g' p ρ α σ) (ι' x) * V x σ *
          pderiv3 a (fun y => ι' y α) x * pderiv3 b (fun y => ι' y β) x) +
      (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ α μ * christoffel4 g' (ι' x) μ β σ) *
          V x σ * pderiv3 a (fun y => ι' y α) x * pderiv3 b (fun y => ι' y β) x) -
      (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ β μ * christoffel4 g' (ι' x) μ α σ) *
          V x σ * pderiv3 a (fun y => ι' y α) x * pderiv3 b (fun y => ι' y β) x) := by
    unfold riemann4
    have hsub_Γ : ∀ (α β σ : Fin 4),
        (∑ μ : Fin 4,
          (christoffel4 g' (ι' x) ρ α μ * christoffel4 g' (ι' x) μ β σ -
           christoffel4 g' (ι' x) ρ β μ * christoffel4 g' (ι' x) μ α σ)) =
        (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ α μ * christoffel4 g' (ι' x) μ β σ) -
        (∑ μ : Fin 4, christoffel4 g' (ι' x) ρ β μ * christoffel4 g' (ι' x) μ α σ) :=
      fun _ _ _ => Finset.sum_sub_distrib _ _
    simp_rw [hsub_Γ]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun β _ => by ring
  rw [hrhs_split]
  linarith [hcross_eq]

/-- **Initial-Slice Riemann Curvature Vanishing Theorem**:
If `(g₀, k₀)` embeds isometrically into flat 4D Minkowski spacetime `(ℝ^{1+3}, m)` via `(ι_M, n_M)`
(`InducesCauchyData4`), then *every* `C³` 4D Einstein vacuum metric `g^{(4)}` (`Ric^{(4)} = 0`) on an
open domain `U ⊆ ℝ^{1+3}` inducing `(g₀, k₀)` along `(ι, n₀)` satisfies
`Rm^{(4)}(g^{(4)})(ι(x)) = 0` at every point `ι(x)` (`x ∈ ℝ³`) of the initial hypersurface. -/
theorem riemann4_eq_zero_on_slice
    {g0 k0 : Sym2Field3}
    (hg0_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk0_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hg0_riem : IsRiemannianMetric3 g0 Set.univ)
    {ιM : Vec3 → SpacetimePt4} {nM : Vec3 → Fin 4 → ℝ}
    (hindM : InducesCauchyData4 minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) ιM nM g0 k0)
    {U : Set SpacetimePt4} {g4 : Sym2Field4} {T_time : SpacetimePt4 → Fin 4 → ℝ}
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hU_open : IsOpen U)
    (hg4_cd : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hvac4 : SatisfiesEinsteinVacuum4 g4 U)
    (hind : InducesCauchyData4 g4 U T_time ι n0 g0 k0)
    (x : Vec3) (ρ σ α β : Fin 4) :
    riemann4 g4 (ι x) ρ σ α β = 0 := by
  have hxU : ι x ∈ U := hind.mapsTo x
  have hlor : IsLorentzianMetric4 g4 U := hvac4.lorentzian
  have hlorM : IsLorentzianMetric4 minkowskiMetric4 Set.univ :=
    satisfiesEinsteinVacuum4_minkowskiMetric4.lorentzian
  have hg0_inv_cd : ∀ i j : Fin 3, ContDiff ℝ 3 (fun y => (g0 y)⁻¹ i j) := by
    have hdet3 : ∀ M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ p q : Fin 3, ContDiff ℝ 3 (fun y => M y p q)) →
        ContDiff ℝ 3 (fun y => (M y).det) := by
      intro M hM
      have heqM : (fun y => (M y).det) =
          fun y => ∑ σ' : Equiv.Perm (Fin 3),
            ((Equiv.Perm.sign σ' : ℤ) : ℝ) * ∏ k : Fin 3, M y (σ' k) k := by
        ext y
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ' _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
      rw [heqM]
      refine ContDiff.sum fun σ' _ => contDiff_const.mul ?_
      have hp : ∀ s : Finset (Fin 3), ContDiff ℝ 3 (fun y => ∏ k ∈ s, M y (σ' k) k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contDiff_const
        | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hM (σ' a) a).mul ih
      exact hp Finset.univ
    have hdet_cd : ContDiff ℝ 3 (fun y => (g0 y).det) := hdet3 g0 hg0_smooth
    intro i j
    have hadj_cd : ContDiff ℝ 3 (fun y => (g0 y).adjugate i j) := by
      have heq : (fun y => (g0 y).adjugate i j) =
          fun y => ((g0 y).updateRow j (Pi.single i 1)).det := by
        ext y; rw [Matrix.adjugate_apply]
      rw [heq]
      refine hdet3 _ fun p q => ?_
      by_cases hpj : p = j
      · subst hpj
        have : (fun y => (g0 y).updateRow p (Pi.single i 1) p q) =
            fun _ => (Pi.single i (1 : ℝ) : Fin 3 → ℝ) q := by
          ext y; simp [Matrix.updateRow_self]
        rw [this]; exact contDiff_const
      · have : (fun y => (g0 y).updateRow j (Pi.single i 1) p q) = fun y => g0 y p q := by
          ext y; simp [Matrix.updateRow_ne hpj]
        rw [this]; exact hg0_smooth p q
    have hinv_eq : (fun y => (g0 y)⁻¹ i j) =
        fun y => ((g0 y).det)⁻¹ * (g0 y).adjugate i j := by
      ext y
      have hinv_mat : (g0 y)⁻¹ = ((g0 y).det)⁻¹ • (g0 y).adjugate := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      have h1 := congrFun (congrFun hinv_mat i) j
      simpa [Matrix.smul_apply, smul_eq_mul] using h1
    rw [hinv_eq]
    exact (hdet_cd.inv fun y => ne_of_gt (hg0_riem y (Set.mem_univ y)).det_pos).mul hadj_cd
  have hGW_diff : ∀ (c : Fin 3) (B D : Fin 4),
      DifferentiableAt ℝ (fun y => sliceGW4 g0 k0 y c B D) x := by
    intro c B D
    have hGW_cd : ContDiff ℝ 2 (fun y => sliceGW4 g0 k0 y c B D) := by
      unfold sliceGW4
      refine ContDiff.sum fun C _ => ?_
      have hGinv_cd : ContDiff ℝ 2 (fun y => sliceBlockMetricInv4 g0 y D C) := by
        refine Fin.cases ?_ (fun i => ?_) D <;> refine Fin.cases ?_ (fun j => ?_) C <;>
          dsimp [sliceBlockMetricInv4]
        · exact contDiff_const
        · exact contDiff_const
        · exact contDiff_const
        · exact (hg0_inv_cd i j).of_le (by norm_num)
      refine hGinv_cd.mul ?_
      refine Fin.cases ?_ (fun j => ?_) B <;> refine Fin.cases ?_ (fun l => ?_) C <;> dsimp
      · exact contDiff_const
      · exact hk0_smooth c l
      · exact (hk0_smooth c j).neg
      · have hdg : ∀ (p q r : Fin 3), ContDiff ℝ 2 (pderiv3 p (fun y => g0 y q r)) :=
          fun p q r => contDiff_pderiv3_br4 (n := 2) (hg0_smooth q r) p
        exact contDiff_const.mul (((hdg c j l).add (hdg j c l)).sub (hdg l c j))
    exact ((hGW_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero) x
  have hcomm_universal : ∀ {g' : Sym2Field4} {U' : Set SpacetimePt4}
      {T' : SpacetimePt4 → Fin 4 → ℝ} {ι' : Vec3 → SpacetimePt4} {n' : Vec3 → Fin 4 → ℝ},
      IsOpen U' →
      (∀ μ ν : Fin 4, ContDiffOn ℝ 3 (fun p => g' p μ ν) U') →
      IsLorentzianMetric4 g' U' →
      InducesCauchyData4 g' U' T' ι' n' g0 k0 →
      ∀ (A B : Fin 4) (a b : Fin 3),
        (∑ τ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4,
          riemannCov4 g' (ι' x) τ μ ν κ *
            sliceFrame4 ι' n' x τ A * sliceFrame4 ι' n' x μ B *
            sliceFrame4 ι' n' x ν a.succ * sliceFrame4 ι' n' x κ b.succ) =
        ∑ C : Fin 4, sliceBlockMetric4 g0 x A C *
          ((pderiv3 a (fun y => sliceGW4 g0 k0 y b B C) x -
            pderiv3 b (fun y => sliceGW4 g0 k0 y a B C) x) +
           ∑ D : Fin 4,
             (sliceGW4 g0 k0 x b B D * sliceGW4 g0 k0 x a D C -
              sliceGW4 g0 k0 x a B D * sliceGW4 g0 k0 x b D C)) := by
    intro g' U' T' ι' n' hU' hg' hlor' hind' A B a b
    have hι_coord : ∀ μ : Fin 4, ContDiff ℝ 3 (fun y => ι' y μ) := fun μ =>
      ((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hind'.contDiff_ι
    have hE_cd2 : ∀ C μ : Fin 4, ContDiff ℝ 2 (fun y => sliceFrameCol4 ι' n' C y μ) := by
      intro C μ
      refine Fin.cases ?_ (fun i => ?_) C
      · simpa [sliceFrameCol4, sliceFrame4] using hind'.contDiff_n μ
      · simpa [sliceFrameCol4, sliceFrame4] using contDiff_pderiv3_br4 (n := 2) (hι_coord μ) i
    have hE_diff : ∀ C μ : Fin 4, DifferentiableAt ℝ (fun y => sliceFrameCol4 ι' n' C y μ) x :=
      fun C μ => ((hE_cd2 C μ).of_le (by norm_num)).differentiable one_ne_zero x
    have hcov2 : ∀ (c d : Fin 3) (μ : Fin 4),
        sliceCov4 g' ι' c (sliceCov4 g' ι' d (sliceFrameCol4 ι' n' B)) x μ =
          ∑ C : Fin 4,
            (pderiv3 c (fun y => sliceGW4 g0 k0 y d B C) x +
              ∑ D : Fin 4, sliceGW4 g0 k0 x d B D * sliceGW4 g0 k0 x c D C) *
            sliceFrame4 ι' n' x μ C := by
      intro c d μ
      have hfn_eq : sliceCov4 g' ι' d (sliceFrameCol4 ι' n' B) =
          fun y ν => ∑ D : Fin 4, sliceGW4 g0 k0 y d B D * sliceFrameCol4 ι' n' D y ν := by
        ext y ν
        exact sliceCov4_sliceFrame4_eq_sliceGW4 hU' hg' hlor' hg0_riem hind' y d B ν
      rw [hfn_eq]
      unfold sliceCov4
      change pderiv3 c (fun y => ∑ D : Fin 4,
        sliceGW4 g0 k0 y d B D * sliceFrameCol4 ι' n' D y μ) x + _ = _
      rw [pderiv3_finset_sum Finset.univ fun D _ => (hGW_diff d B D).fun_mul (hE_diff D μ)]
      have h1 :
          (∑ D : Fin 4, pderiv3 c (fun y => sliceGW4 g0 k0 y d B D * sliceFrameCol4 ι' n' D y μ) x) +
          (∑ γ : Fin 4, ∑ δ : Fin 4,
            christoffel4 g' (ι' x) μ γ δ * pderiv3 c (fun y => ι' y γ) x *
              ∑ D : Fin 4, sliceGW4 g0 k0 x d B D * sliceFrameCol4 ι' n' D x δ) =
          (∑ C : Fin 4, pderiv3 c (fun y => sliceGW4 g0 k0 y d B C) x * sliceFrame4 ι' n' x μ C) +
          (∑ D : Fin 4, sliceGW4 g0 k0 x d B D *
            sliceCov4 g' ι' c (sliceFrameCol4 ι' n' D) x μ) := by
        have hp : ∀ D : Fin 4,
            pderiv3 c (fun y => sliceGW4 g0 k0 y d B D * sliceFrameCol4 ι' n' D y μ) x =
              pderiv3 c (fun y => sliceGW4 g0 k0 y d B D) x * sliceFrameCol4 ι' n' D x μ +
              sliceGW4 g0 k0 x d B D * pderiv3 c (fun y => sliceFrameCol4 ι' n' D y μ) x :=
          fun D => pderiv3_mul_br4 (hGW_diff d B D) (hE_diff D μ) c
        simp_rw [hp]
        unfold sliceCov4 sliceFrameCol4
        simp only [Fin.sum_univ_four]
        ring
      rw [h1]
      simp_rw [sliceCov4_sliceFrame4_eq_sliceGW4 hU' hg' hlor' hg0_riem hind' x c _ μ]
      simp only [Fin.sum_univ_four]
      ring
    have hcomm_mu : ∀ μ : Fin 4,
        (∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
          riemann4 g' (ι' x) μ σ' α' β' * sliceFrame4 ι' n' x σ' B *
            sliceFrame4 ι' n' x α' a.succ * sliceFrame4 ι' n' x β' b.succ) =
        ∑ C : Fin 4,
          ((pderiv3 a (fun y => sliceGW4 g0 k0 y b B C) x -
            pderiv3 b (fun y => sliceGW4 g0 k0 y a B C) x) +
           ∑ D : Fin 4,
             (sliceGW4 g0 k0 x b B D * sliceGW4 g0 k0 x a D C -
              sliceGW4 g0 k0 x a B D * sliceGW4 g0 k0 x b D C)) *
          sliceFrame4 ι' n' x μ C := by
      intro μ
      have hc := sliceCov4_comm_eq_riemann4 hU' hg' hlor' hind'.mapsTo hind'.contDiff_ι
        (hE_cd2 B) x a b μ
      have heq_lhs :
          (∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
            riemann4 g' (ι' x) μ σ' α' β' * sliceFrame4 ι' n' x σ' B *
              sliceFrame4 ι' n' x α' a.succ * sliceFrame4 ι' n' x β' b.succ) =
          (∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
            riemann4 g' (ι' x) μ σ' α' β' * sliceFrameCol4 ι' n' B x σ' *
              pderiv3 a (fun y => ι' y α') x * pderiv3 b (fun y => ι' y β') x) := rfl
      rw [heq_lhs, ← hc, hcov2 a b μ, hcov2 b a μ]
      simp only [Fin.sum_univ_four]
      ring
    have hgram := (sliceFrame4_gram_and_inv hlor' hg0_riem hind' x).1
    have hgram_entry : ∀ C : Fin 4,
        (∑ τ : Fin 4, ∑ μ : Fin 4,
          g' (ι' x) τ μ * sliceFrame4 ι' n' x τ A * sliceFrame4 ι' n' x μ C) =
        sliceBlockMetric4 g0 x A C := by
      intro C
      have h := congrFun (congrFun hgram A) C
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
      rw [← h]
      simp only [Fin.sum_univ_four]
      ring
    have hlhs_contract :
        (∑ τ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4,
          riemannCov4 g' (ι' x) τ μ ν κ *
            sliceFrame4 ι' n' x τ A * sliceFrame4 ι' n' x μ B *
            sliceFrame4 ι' n' x ν a.succ * sliceFrame4 ι' n' x κ b.succ) =
        ∑ τ : Fin 4, ∑ ρ' : Fin 4,
          g' (ι' x) τ ρ' * sliceFrame4 ι' n' x τ A *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4,
              riemann4 g' (ι' x) ρ' μ ν κ * sliceFrame4 ι' n' x μ B *
                sliceFrame4 ι' n' x ν a.succ * sliceFrame4 ι' n' x κ b.succ) := by
      unfold riemannCov4
      refine Finset.sum_congr rfl fun τ _ => ?_
      calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4,
              (∑ ρ' : Fin 4, g' (ι' x) τ ρ' * riemann4 g' (ι' x) ρ' μ ν κ) *
                sliceFrame4 ι' n' x τ A * sliceFrame4 ι' n' x μ B *
                sliceFrame4 ι' n' x ν a.succ * sliceFrame4 ι' n' x κ b.succ)
          = ∑ μ : Fin 4, ∑ ρ' : Fin 4,
              g' (ι' x) τ ρ' * sliceFrame4 ι' n' x τ A *
                (∑ ν : Fin 4, ∑ κ : Fin 4,
                  riemann4 g' (ι' x) ρ' μ ν κ * sliceFrame4 ι' n' x μ B *
                    sliceFrame4 ι' n' x ν a.succ * sliceFrame4 ι' n' x κ b.succ) := by
              refine Finset.sum_congr rfl fun μ _ => ?_
              trans (∑ ν : Fin 4, ∑ ρ' : Fin 4, ∑ κ : Fin 4,
                g' (ι' x) τ ρ' * sliceFrame4 ι' n' x τ A *
                  (riemann4 g' (ι' x) ρ' μ ν κ * sliceFrame4 ι' n' x μ B *
                    sliceFrame4 ι' n' x ν a.succ * sliceFrame4 ι' n' x κ b.succ))
              · refine Finset.sum_congr rfl fun ν _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ρ' _ => ?_
                simp_rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun κ _ => by ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ρ' _ => ?_
                simp_rw [← Finset.mul_sum]
        _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ρ' _ => ?_
              rw [← Finset.mul_sum]
    rw [hlhs_contract]
    simp_rw [hcomm_mu]
    have hswap :
        (∑ τ : Fin 4, ∑ ρ' : Fin 4,
          g' (ι' x) τ ρ' * sliceFrame4 ι' n' x τ A *
            ∑ C : Fin 4,
              ((pderiv3 a (fun y => sliceGW4 g0 k0 y b B C) x -
                pderiv3 b (fun y => sliceGW4 g0 k0 y a B C) x) +
               ∑ D : Fin 4,
                 (sliceGW4 g0 k0 x b B D * sliceGW4 g0 k0 x a D C -
                  sliceGW4 g0 k0 x a B D * sliceGW4 g0 k0 x b D C)) *
              sliceFrame4 ι' n' x ρ' C) =
        ∑ C : Fin 4,
          (∑ τ : Fin 4, ∑ ρ' : Fin 4,
            g' (ι' x) τ ρ' * sliceFrame4 ι' n' x τ A * sliceFrame4 ι' n' x ρ' C) *
          ((pderiv3 a (fun y => sliceGW4 g0 k0 y b B C) x -
            pderiv3 b (fun y => sliceGW4 g0 k0 y a B C) x) +
           ∑ D : Fin 4,
             (sliceGW4 g0 k0 x b B D * sliceGW4 g0 k0 x a D C -
              sliceGW4 g0 k0 x a B D * sliceGW4 g0 k0 x b D C)) := by
      let coeff : Fin 4 → ℝ := fun C =>
        (pderiv3 a (fun y => sliceGW4 g0 k0 y b B C) x -
          pderiv3 b (fun y => sliceGW4 g0 k0 y a B C) x) +
         ∑ D : Fin 4,
           (sliceGW4 g0 k0 x b B D * sliceGW4 g0 k0 x a D C -
            sliceGW4 g0 k0 x a B D * sliceGW4 g0 k0 x b D C)
      change (∑ τ : Fin 4, ∑ ρ' : Fin 4,
          g' (ι' x) τ ρ' * sliceFrame4 ι' n' x τ A *
            ∑ C : Fin 4, coeff C * sliceFrame4 ι' n' x ρ' C) =
        ∑ C : Fin 4,
          (∑ τ : Fin 4, ∑ ρ' : Fin 4,
            g' (ι' x) τ ρ' * sliceFrame4 ι' n' x τ A * sliceFrame4 ι' n' x ρ' C) * coeff C
      simp only [Fin.sum_univ_four]
      ring
    rw [hswap]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hgram_entry C]
  have hriemM0 : ∀ (p : SpacetimePt4) (τ' σ' α' β' : Fin 4),
      riemannCov4 minkowskiMetric4 p τ' σ' α' β' = 0 := by
    intro p τ' σ' α' β'
    unfold riemannCov4 riemann4
    have hΓ0 : ∀ q : SpacetimePt4, ∀ μ ν κ : Fin 4,
        christoffel4 minkowskiMetric4 q μ ν κ = 0 := christoffel4_minkowskiMetric4
    simp [hΓ0, pderivE4, fderiv_const_apply]
  let E := sliceFrame4 ι n0 x
  let Em : Fin 4 → Fin 4 → ℝ := fun μ ν => E μ ν
  let Rframe : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun A B C D =>
    ∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
      riemannCov4 g4 (ι x) τ' σ' α' β' * Em τ' A * Em σ' B * Em α' C * Em β' D
  have hRf_tang : ∀ (A B : Fin 4) (a b : Fin 3), Rframe A B a.succ b.succ = 0 := by
    intro A B a b
    dsimp only [Rframe, Em, E]
    have hM_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ 3 (fun p => minkowskiMetric4 p μ ν) Set.univ :=
      fun _ _ => contDiffOn_const
    rw [hcomm_universal hU_open hg4_cd hlor hind A B a b,
      ← hcomm_universal isOpen_univ hM_cd hlorM hindM A B a b]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [hriemM0]; ring
  have hRf_pair : ∀ A B C D : Fin 4, Rframe A B C D = Rframe C D A B := by
    intro A B C D
    dsimp only [Rframe]
    have hps : ∀ τ' σ' α' β' : Fin 4,
        riemannCov4 g4 (ι x) τ' σ' α' β' = riemannCov4 g4 (ι x) α' β' τ' σ' :=
      fun τ' σ' α' β' => riemannCov4_pair_symm hU_open hg4_cd hlor hxU τ' σ' α' β'
    conv_lhs =>
      arg 2; ext τ'; arg 2; ext σ'; arg 2; ext α'; arg 2; ext β'
      rw [hps τ' σ' α' β']
    calc (∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
            riemannCov4 g4 (ι x) α' β' τ' σ' * Em τ' A * Em σ' B * Em α' C * Em β' D)
        = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
            riemannCov4 g4 (ι x) q.1 q.2 p.1 p.2 * Em p.1 A * Em p.2 B * Em q.1 C * Em q.2 D := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun σ' _ => ?_
            rw [Fintype.sum_prod_type]
      _ = ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
            riemannCov4 g4 (ι x) q.1 q.2 p.1 p.2 * Em q.1 C * Em q.2 D * Em p.1 A * Em p.2 B := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => ?_
            rw [Fintype.sum_prod_type]
  have hRf_skewL : ∀ A B C D : Fin 4, Rframe A B C D = - Rframe B A C D := by
    intro A B C D
    dsimp only [Rframe]
    have hsl : ∀ τ' σ' α' β' : Fin 4,
        riemannCov4 g4 (ι x) τ' σ' α' β' = - riemannCov4 g4 (ι x) σ' τ' α' β' :=
      fun τ' σ' α' β' => riemannCov4_skew_left hU_open hg4_cd hlor hxU τ' σ' α' β'
    conv_lhs =>
      arg 2; ext τ'; arg 2; ext σ'; arg 2; ext α'; arg 2; ext β'
      rw [hsl τ' σ' α' β']
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun β' _ => by ring
  have hRf_skewR : ∀ A B C D : Fin 4, Rframe A B C D = - Rframe A B D C := by
    intro A B C D
    dsimp only [Rframe]
    have hsr : ∀ τ' σ' α' β' : Fin 4,
        riemannCov4 g4 (ι x) τ' σ' α' β' = - riemannCov4 g4 (ι x) τ' σ' β' α' :=
      fun τ' σ' α' β' => riemannCov4_skew_right g4 (ι x) τ' σ' α' β'
    conv_lhs =>
      arg 2; ext τ'; arg 2; ext σ'; arg 2; ext α'; arg 2; ext β'
      rw [hsr τ' σ' α' β']
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α' _ => by ring
  obtain ⟨_, hE_unit, hginv⟩ := sliceFrame4_gram_and_inv hlor hg0_riem hind x
  have hId := (g4_mul_inv_of_lorentzian hlor hxU).2.1
  have hRf_0i0j : ∀ i j : Fin 3, Rframe 0 i.succ 0 j.succ = 0 := by
    intro i j
    have hric0 :
        ∑ σ' : Fin 4, ∑ β' : Fin 4,
          ricci4 g4 (ι x) σ' β' * Em σ' i.succ * Em β' j.succ = 0 := by
      simp [hvac4.ricci_eq_zero (ι x) hxU]
    have hric_eq_cov : ∀ σ' β' : Fin 4,
        ricci4 g4 (ι x) σ' β' =
          ∑ μ' : Fin 4, ∑ τ' : Fin 4, (g4 (ι x))⁻¹ μ' τ' * riemannCov4 g4 (ι x) τ' σ' μ' β' := by
      intro σ' β'
      unfold ricci4 riemannCov4
      have h1 :
          (∑ μ' : Fin 4, ∑ τ' : Fin 4,
            (g4 (ι x))⁻¹ μ' τ' * ∑ ρ' : Fin 4, g4 (ι x) τ' ρ' * riemann4 g4 (ι x) ρ' σ' μ' β') =
          ∑ μ' : Fin 4, ∑ ρ' : Fin 4,
            (∑ τ' : Fin 4, (g4 (ι x))⁻¹ μ' τ' * g4 (ι x) τ' ρ') *
              riemann4 g4 (ι x) ρ' σ' μ' β' := by
        simp only [Fin.sum_univ_four]
        ring
      rw [h1]
      refine Finset.sum_congr rfl fun μ' _ => ?_
      have hdelta : ∀ ρ' : Fin 4,
          (∑ τ' : Fin 4, (g4 (ι x))⁻¹ μ' τ' * g4 (ι x) τ' ρ') = if μ' = ρ' then 1 else 0 :=
        fun ρ' => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId μ') ρ'
      simp_rw [hdelta]
      simp
    simp_rw [hric_eq_cov, hginv] at hric0
    have htrace :
        (∑ σ' : Fin 4, ∑ β' : Fin 4,
          (∑ μ' : Fin 4, ∑ τ' : Fin 4,
            (E * sliceBlockMetricInv4 g0 x * Eᵀ) μ' τ' *
              riemannCov4 g4 (ι x) τ' σ' μ' β') *
          Em σ' i.succ * Em β' j.succ) =
        ∑ C : Fin 4, ∑ D : Fin 4,
          sliceBlockMetricInv4 g0 x C D * Rframe D i.succ C j.succ := by
      have hexp_inv : ∀ μ' τ' : Fin 4,
          (E * sliceBlockMetricInv4 g0 x * Eᵀ) μ' τ' =
            ∑ C : Fin 4, ∑ D : Fin 4, sliceBlockMetricInv4 g0 x C D * Em μ' C * Em τ' D := by
        intro μ' τ'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Em]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun C _ => by ring
      simp_rw [hexp_inv]
      dsimp only [Rframe]
      calc (∑ σ' : Fin 4, ∑ β' : Fin 4,
              (∑ μ' : Fin 4, ∑ τ' : Fin 4,
                (∑ C : Fin 4, ∑ D : Fin 4, sliceBlockMetricInv4 g0 x C D * Em μ' C * Em τ' D) *
                  riemannCov4 g4 (ι x) τ' σ' μ' β') *
              Em σ' i.succ * Em β' j.succ)
          = ∑ σ' : Fin 4, ∑ β' : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
              sliceBlockMetricInv4 g0 x C D *
                (∑ τ' : Fin 4, ∑ μ' : Fin 4,
                  riemannCov4 g4 (ι x) τ' σ' μ' β' * Em τ' D * Em σ' i.succ * Em μ' C * Em β' j.succ) := by
              refine Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun β' _ => ?_
              simp only [Fin.sum_univ_four]
              ring
        _ = ∑ C : Fin 4, ∑ D : Fin 4,
              sliceBlockMetricInv4 g0 x C D *
                (∑ σ' : Fin 4, ∑ β' : Fin 4, ∑ τ' : Fin 4, ∑ μ' : Fin 4,
                  riemannCov4 g4 (ι x) τ' σ' μ' β' * Em τ' D * Em σ' i.succ * Em μ' C * Em β' j.succ) := by
              trans (∑ C : Fin 4, ∑ σ' : Fin 4, ∑ D : Fin 4, ∑ β' : Fin 4,
                sliceBlockMetricInv4 g0 x C D *
                  (∑ τ' : Fin 4, ∑ μ' : Fin 4,
                    riemannCov4 g4 (ι x) τ' σ' μ' β' * Em τ' D * Em σ' i.succ * Em μ' C * Em β' j.succ))
              · trans (∑ σ' : Fin 4, ∑ C : Fin 4, ∑ β' : Fin 4, ∑ D : Fin 4,
                  sliceBlockMetricInv4 g0 x C D *
                    (∑ τ' : Fin 4, ∑ μ' : Fin 4,
                      riemannCov4 g4 (ι x) τ' σ' μ' β' * Em τ' D * Em σ' i.succ * Em μ' C * Em β' j.succ))
                · refine Finset.sum_congr rfl fun σ' _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun σ' _ =>
                    Finset.sum_comm
              · refine Finset.sum_congr rfl fun C _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun D _ => ?_
                simp_rw [← Finset.mul_sum]
        _ = _ := by
              refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
              congr 1
              trans (∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4,
                riemannCov4 g4 (ι x) τ' σ' μ' β' * Em τ' D * Em σ' i.succ * Em μ' C * Em β' j.succ)
              · trans (∑ σ' : Fin 4, ∑ τ' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4,
                  riemannCov4 g4 (ι x) τ' σ' μ' β' * Em τ' D * Em σ' i.succ * Em μ' C * Em β' j.succ)
                · refine Finset.sum_congr rfl fun σ' _ => Finset.sum_comm
                · exact Finset.sum_comm
              · refine Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun σ' _ =>
                  Finset.sum_comm
    rw [htrace, Fin.sum_univ_succ] at hric0
    rw [Fin.sum_univ_succ] at hric0
    have h0_row : ∀ d : Fin 3, sliceBlockMetricInv4 g0 x 0 d.succ = 0 := fun _ => rfl
    have h0_col : ∀ c : Fin 3, sliceBlockMetricInv4 g0 x c.succ 0 = 0 := fun _ => rfl
    have h00 : sliceBlockMetricInv4 g0 x 0 0 = -1 := rfl
    have hcd_zero : ∀ c d : Fin 3, Rframe d.succ i.succ c.succ j.succ = 0 := by
      intro c d
      rw [hRf_pair]
      exact hRf_tang c.succ j.succ d i
    have htail :
        (∑ c : Fin 3, ∑ D : Fin 4,
          sliceBlockMetricInv4 g0 x c.succ D * Rframe D i.succ c.succ j.succ) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Fin.sum_univ_succ, h0_col c, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [hcd_zero c d, mul_zero]
    simp only [h00, h0_row, zero_mul, Finset.sum_const_zero, add_zero, htail] at hric0
    linarith
  have hRf_all : ∀ A B C D : Fin 4, Rframe A B C D = 0 := by
    intro A B C D
    refine Fin.cases ?_ (fun i => ?_) A <;>
      refine Fin.cases ?_ (fun j => ?_) B <;>
      refine Fin.cases ?_ (fun k => ?_) C <;>
      refine Fin.cases ?_ (fun l => ?_) D
    · have := hRf_skewL 0 0 0 0; linarith
    · have := hRf_skewL 0 0 0 l.succ; linarith
    · have := hRf_skewL 0 0 k.succ 0; linarith
    · exact hRf_tang 0 0 k l
    · have := hRf_skewR 0 j.succ 0 0; linarith
    · exact hRf_0i0j j l
    · rw [hRf_skewR 0 j.succ k.succ 0, hRf_0i0j j k, neg_zero]
    · exact hRf_tang 0 j.succ k l
    · have := hRf_skewR i.succ 0 0 0; linarith
    · rw [hRf_skewL i.succ 0 0 l.succ, hRf_0i0j i l, neg_zero]
    · rw [hRf_skewL i.succ 0 k.succ 0, hRf_skewR 0 i.succ k.succ 0, hRf_0i0j i k, neg_zero, neg_zero]
    · exact hRf_tang i.succ 0 k l
    · rw [hRf_pair]; exact hRf_tang 0 0 i j
    · rw [hRf_pair]; exact hRf_tang 0 l.succ i j
    · rw [hRf_pair]; exact hRf_tang k.succ 0 i j
    · exact hRf_tang i.succ j.succ k l
  have hEinv_mul : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  have hEd : ∀ μ ν : Fin 4, (∑ A : Fin 4, E μ A * E⁻¹ A ν) = if μ = ν then 1 else 0 :=
    fun μ ν => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hEinv_mul μ) ν
  -- Peel off `E` one slot at a time
  have hinvert_slot : ∀ (F : Fin 4 → ℝ),
      (∀ D' : Fin 4, ∑ μ : Fin 4, F μ * Em μ D' = 0) → ∀ ν : Fin 4, F ν = 0 := by
    intro F hF0 ν
    have h0 : ∑ D' : Fin 4, (∑ μ : Fin 4, F μ * Em μ D') * E⁻¹ D' ν = 0 := by
      simp [hF0]
    have h1 :
        (∑ D' : Fin 4, (∑ μ : Fin 4, F μ * Em μ D') * E⁻¹ D' ν) =
        ∑ μ : Fin 4, F μ * (∑ D' : Fin 4, E μ D' * E⁻¹ D' ν) := by
      dsimp only [Em]
      simp only [Fin.sum_univ_four]
      ring
    rw [h1] at h0
    simp_rw [hEd] at h0
    simpa using h0
  have hRf3 : ∀ A B C μ4 : Fin 4,
      ∑ μ1 : Fin 4, ∑ μ2 : Fin 4, ∑ μ3 : Fin 4,
        riemannCov4 g4 (ι x) μ1 μ2 μ3 μ4 * Em μ1 A * Em μ2 B * Em μ3 C = 0 := by
    intro A B C μ4
    refine hinvert_slot (fun μ4' =>
      ∑ μ1 : Fin 4, ∑ μ2 : Fin 4, ∑ μ3 : Fin 4,
        riemannCov4 g4 (ι x) μ1 μ2 μ3 μ4' * Em μ1 A * Em μ2 B * Em μ3 C) (fun D' => ?_) μ4
    have hp :
        (∑ μ4' : Fin 4,
          (∑ μ1 : Fin 4, ∑ μ2 : Fin 4, ∑ μ3 : Fin 4,
            riemannCov4 g4 (ι x) μ1 μ2 μ3 μ4' * Em μ1 A * Em μ2 B * Em μ3 C) *
          Em μ4' D') = Rframe A B C D' := by
      dsimp only [Rframe]
      trans (∑ μ1 : Fin 4, ∑ μ2 : Fin 4, ∑ μ4' : Fin 4, ∑ μ3 : Fin 4,
          riemannCov4 g4 (ι x) μ1 μ2 μ3 μ4' * Em μ1 A * Em μ2 B * Em μ3 C * Em μ4' D')
      · trans (∑ μ4' : Fin 4, ∑ μ1 : Fin 4, ∑ μ2 : Fin 4, ∑ μ3 : Fin 4,
            riemannCov4 g4 (ι x) μ1 μ2 μ3 μ4' * Em μ1 A * Em μ2 B * Em μ3 C * Em μ4' D')
        · refine Finset.sum_congr rfl fun μ4' _ => ?_
          simp_rw [Finset.sum_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ1 _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun μ1 _ => Finset.sum_congr rfl fun μ2 _ => Finset.sum_comm
    rw [hp, hRf_all]
  have hRf2 : ∀ A B μ3 μ4 : Fin 4,
      ∑ μ1 : Fin 4, ∑ μ2 : Fin 4,
        riemannCov4 g4 (ι x) μ1 μ2 μ3 μ4 * Em μ1 A * Em μ2 B = 0 := by
    intro A B μ3 μ4
    refine hinvert_slot (fun μ3' =>
      ∑ μ1 : Fin 4, ∑ μ2 : Fin 4,
        riemannCov4 g4 (ι x) μ1 μ2 μ3' μ4 * Em μ1 A * Em μ2 B) (fun C => ?_) μ3
    have hp :
        (∑ μ3' : Fin 4,
          (∑ μ1 : Fin 4, ∑ μ2 : Fin 4,
            riemannCov4 g4 (ι x) μ1 μ2 μ3' μ4 * Em μ1 A * Em μ2 B) * Em μ3' C) =
        ∑ μ1 : Fin 4, ∑ μ2 : Fin 4, ∑ μ3' : Fin 4,
          riemannCov4 g4 (ι x) μ1 μ2 μ3' μ4 * Em μ1 A * Em μ2 B * Em μ3' C := by
      trans (∑ μ3' : Fin 4, ∑ μ1 : Fin 4, ∑ μ2 : Fin 4,
          riemannCov4 g4 (ι x) μ1 μ2 μ3' μ4 * Em μ1 A * Em μ2 B * Em μ3' C)
      · refine Finset.sum_congr rfl fun μ3' _ => ?_
        simp_rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ1 _ => Finset.sum_comm
    rw [hp, hRf3]
  have hRf1 : ∀ A μ2 μ3 μ4 : Fin 4,
      ∑ μ1 : Fin 4, riemannCov4 g4 (ι x) μ1 μ2 μ3 μ4 * Em μ1 A = 0 := by
    intro A μ2 μ3 μ4
    refine hinvert_slot (fun μ2' =>
      ∑ μ1 : Fin 4, riemannCov4 g4 (ι x) μ1 μ2' μ3 μ4 * Em μ1 A) (fun B => ?_) μ2
    have hp :
        (∑ μ2' : Fin 4,
          (∑ μ1 : Fin 4, riemannCov4 g4 (ι x) μ1 μ2' μ3 μ4 * Em μ1 A) * Em μ2' B) =
        ∑ μ1 : Fin 4, ∑ μ2' : Fin 4,
          riemannCov4 g4 (ι x) μ1 μ2' μ3 μ4 * Em μ1 A * Em μ2' B := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hp, hRf2]
  have hRcov0 : ∀ τ' σ' α' β' : Fin 4, riemannCov4 g4 (ι x) τ' σ' α' β' = 0 :=
    fun τ' σ' α' β' => hinvert_slot (fun μ1 => riemannCov4 g4 (ι x) μ1 σ' α' β')
      (fun A => hRf1 A σ' α' β') τ'
  have hR_rec :
      riemann4 g4 (ι x) ρ σ α β =
        ∑ τ' : Fin 4, (g4 (ι x))⁻¹ ρ τ' * riemannCov4 g4 (ι x) τ' σ α β := by
    unfold riemannCov4
    have h1 :
        (∑ τ' : Fin 4, (g4 (ι x))⁻¹ ρ τ' * ∑ ρ' : Fin 4, g4 (ι x) τ' ρ' *
          riemann4 g4 (ι x) ρ' σ α β) =
        ∑ ρ' : Fin 4, (∑ τ' : Fin 4, (g4 (ι x))⁻¹ ρ τ' * g4 (ι x) τ' ρ') *
          riemann4 g4 (ι x) ρ' σ α β := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h1]
    have hdelta : ∀ ρ' : Fin 4,
        (∑ τ' : Fin 4, (g4 (ι x))⁻¹ ρ τ' * g4 (ι x) τ' ρ') = if ρ = ρ' then 1 else 0 :=
      fun ρ' => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId ρ) ρ'
    simp_rw [hdelta]
    simp
  rw [hR_rec]
  simp [hRcov0]


/-! ### 2. Classical 2nd/contracted Bianchi, dual-free Bel–Robinson current, and Carleman cap -/

/-- Covariant derivative `(∇_λ R)^ρ_{σαβ}(p)` of the `(1, 3)` Riemann tensor. -/
def covDerivRiemann4 (g4 : Sym2Field4) (p : SpacetimePt4) (lam ρ σ α β : Fin 4) : ℝ :=
  pderivE4 lam (fun q => riemann4 g4 q ρ σ α β) p +
    ∑ μ : Fin 4,
      (christoffel4 g4 p ρ lam μ * riemann4 g4 p μ σ α β -
       christoffel4 g4 p μ lam σ * riemann4 g4 p ρ μ α β -
       christoffel4 g4 p μ lam α * riemann4 g4 p ρ σ μ β -
       christoffel4 g4 p μ lam β * riemann4 g4 p ρ σ α μ)

/-- Covariant derivative `(∇_λ R_cov)_{τσαβ}(p)` of the `(0, 4)` lowered Riemann tensor. -/
def covDerivRiemannCov4 (g4 : Sym2Field4) (p : SpacetimePt4) (lam τ σ α β : Fin 4) : ℝ :=
  pderivE4 lam (fun q => riemannCov4 g4 q τ σ α β) p -
    ∑ μ : Fin 4,
      (christoffel4 g4 p μ lam τ * riemannCov4 g4 p μ σ α β +
       christoffel4 g4 p μ lam σ * riemannCov4 g4 p τ μ α β +
       christoffel4 g4 p μ lam α * riemannCov4 g4 p τ σ μ β +
       christoffel4 g4 p μ lam β * riemannCov4 g4 p τ σ α μ)

/-- Classical differential second Bianchi identity
`(∇_λ R)^ρ_{σαβ} + (∇_α R)^ρ_{σβλ} + (∇_β R)^ρ_{σλα} = 0`. -/
lemma covDerivRiemann4_second_bianchi {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (lam ρ σ α β : Fin 4) :
    covDerivRiemann4 g4 p lam ρ σ α β +
      covDerivRiemann4 g4 p α ρ σ β lam +
      covDerivRiemann4 g4 p β ρ σ lam α = 0 := by
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  let Γfn : Fin 4 → Fin 4 → Fin 4 → SpacetimePt4 → ℝ :=
    fun μ ν κ q => christoffel4 g4 q μ ν κ
  have hΓ_diff : ∀ μ ν κ : Fin 4, DifferentiableAt ℝ (Γfn μ ν κ) p :=
    fun μ ν κ => differentiableAt_of_contDiffOn hU (by decide) (hΓ2 μ ν κ) hp
  have hdΓ_diff : ∀ γ μ ν κ : Fin 4, DifferentiableAt ℝ (pderivE4 γ (Γfn μ ν κ)) p :=
    fun γ μ ν κ => differentiableAt_of_contDiffOn hU (by decide)
      (contDiffOn_pderivE4 hU (n := 1) (hΓ2 μ ν κ) γ) hp
  have hΓ_comm : ∀ γ1 γ2 μ ν κ : Fin 4,
      pderivE4 γ1 (pderivE4 γ2 (Γfn μ ν κ)) p = pderivE4 γ2 (pderivE4 γ1 (Γfn μ ν κ)) p :=
    fun γ1 γ2 μ ν κ =>
      pderivE4_comm ((hΓ2 μ ν κ).contDiffAt (hU.mem_nhds hp)) γ1 γ2
  have hΓ_sym : ∀ μ ν κ : Fin 4, christoffel4 g4 p μ ν κ = christoffel4 g4 p μ κ ν :=
    fun μ ν κ => christoffel4_symm hU hlor hp μ ν κ
  have hpderiv_R : ∀ (γ a b : Fin 4),
      pderivE4 γ (fun q => riemann4 g4 q ρ σ a b) p =
        (pderivE4 γ (pderivE4 a (Γfn ρ b σ)) p -
         pderivE4 γ (pderivE4 b (Γfn ρ a σ)) p) +
        ∑ μ : Fin 4,
          ((pderivE4 γ (Γfn ρ a μ) p * christoffel4 g4 p μ b σ +
            christoffel4 g4 p ρ a μ * pderivE4 γ (Γfn μ b σ) p) -
           (pderivE4 γ (Γfn ρ b μ) p * christoffel4 g4 p μ a σ +
            christoffel4 g4 p ρ b μ * pderivE4 γ (Γfn μ a σ) p)) := by
    intro γ a b
    have h1 : (fun q => riemann4 g4 q ρ σ a b) =
        fun q => (pderivE4 a (Γfn ρ b σ) q - pderivE4 b (Γfn ρ a σ) q) +
          ∑ μ : Fin 4, (Γfn ρ a μ q * Γfn μ b σ q - Γfn ρ b μ q * Γfn μ a σ q) := rfl
    rw [h1]
    have hd1 : DifferentiableAt ℝ
        (fun q => pderivE4 a (Γfn ρ b σ) q - pderivE4 b (Γfn ρ a σ) q) p :=
      (hdΓ_diff a ρ b σ).fun_sub (hdΓ_diff b ρ a σ)
    have hd2 : DifferentiableAt ℝ
        (fun q => ∑ μ : Fin 4, (Γfn ρ a μ q * Γfn μ b σ q - Γfn ρ b μ q * Γfn μ a σ q)) p :=
      DifferentiableAt.fun_sum fun μ _ =>
        ((hΓ_diff ρ a μ).fun_mul (hΓ_diff μ b σ)).fun_sub
        ((hΓ_diff ρ b μ).fun_mul (hΓ_diff μ a σ))
    rw [pderivE4_add hd1 hd2 γ, pderivE4_sub (hdΓ_diff a ρ b σ) (hdΓ_diff b ρ a σ) γ,
      pderivE4_finset_sum Finset.univ fun μ _ =>
        ((hΓ_diff ρ a μ).fun_mul (hΓ_diff μ b σ)).fun_sub
        ((hΓ_diff ρ b μ).fun_mul (hΓ_diff μ a σ))]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderivE4_sub ((hΓ_diff ρ a μ).fun_mul (hΓ_diff μ b σ))
      ((hΓ_diff ρ b μ).fun_mul (hΓ_diff μ a σ)) γ,
      pderivE4_mul (hΓ_diff ρ a μ) (hΓ_diff μ b σ) γ,
      pderivE4_mul (hΓ_diff ρ b μ) (hΓ_diff μ a σ) γ]
  unfold covDerivRiemann4
  rw [hpderiv_R lam α β, hpderiv_R α β lam, hpderiv_R β lam α]
  rw [hΓ_comm lam α ρ β σ, hΓ_comm α β ρ lam σ, hΓ_comm β lam ρ α σ]
  have htrail_cancel :
      (∑ μ : Fin 4,
        (- christoffel4 g4 p μ lam α * riemann4 g4 p ρ σ μ β -
         christoffel4 g4 p μ lam β * riemann4 g4 p ρ σ α μ)) +
      (∑ μ : Fin 4,
        (- christoffel4 g4 p μ α β * riemann4 g4 p ρ σ μ lam -
         christoffel4 g4 p μ α lam * riemann4 g4 p ρ σ β μ)) +
      (∑ μ : Fin 4,
        (- christoffel4 g4 p μ β lam * riemann4 g4 p ρ σ μ α -
         christoffel4 g4 p μ β α * riemann4 g4 p ρ σ lam μ)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [hΓ_sym μ α lam, hΓ_sym μ β α, hΓ_sym μ lam β,
      riemann4_skew_right g4 p ρ σ β μ,
      riemann4_skew_right g4 p ρ σ lam μ,
      riemann4_skew_right g4 p ρ σ α μ]
    ring
  have hrem_zero :
      (∑ μ : Fin 4,
        ((pderivE4 lam (Γfn ρ α μ) p * christoffel4 g4 p μ β σ +
          christoffel4 g4 p ρ α μ * pderivE4 lam (Γfn μ β σ) p) -
         (pderivE4 lam (Γfn ρ β μ) p * christoffel4 g4 p μ α σ +
          christoffel4 g4 p ρ β μ * pderivE4 lam (Γfn μ α σ) p) +
         (christoffel4 g4 p ρ lam μ * riemann4 g4 p μ σ α β -
          christoffel4 g4 p μ lam σ * riemann4 g4 p ρ μ α β))) +
      (∑ μ : Fin 4,
        ((pderivE4 α (Γfn ρ β μ) p * christoffel4 g4 p μ lam σ +
          christoffel4 g4 p ρ β μ * pderivE4 α (Γfn μ lam σ) p) -
         (pderivE4 α (Γfn ρ lam μ) p * christoffel4 g4 p μ β σ +
          christoffel4 g4 p ρ lam μ * pderivE4 α (Γfn μ β σ) p) +
         (christoffel4 g4 p ρ α μ * riemann4 g4 p μ σ β lam -
          christoffel4 g4 p μ α σ * riemann4 g4 p ρ μ β lam))) +
      (∑ μ : Fin 4,
        ((pderivE4 β (Γfn ρ lam μ) p * christoffel4 g4 p μ α σ +
          christoffel4 g4 p ρ lam μ * pderivE4 β (Γfn μ α σ) p) -
         (pderivE4 β (Γfn ρ α μ) p * christoffel4 g4 p μ lam σ +
          christoffel4 g4 p ρ α μ * pderivE4 β (Γfn μ lam σ) p) +
         (christoffel4 g4 p ρ β μ * riemann4 g4 p μ σ lam α -
          christoffel4 g4 p μ β σ * riemann4 g4 p ρ μ lam α))) = 0 := by
    unfold riemann4
    dsimp only [Γfn]
    simp only [Fin.sum_univ_four]
    ring
  have hsplit : ∀ (a b c : Fin 4),
      (∑ μ : Fin 4,
        (christoffel4 g4 p ρ a μ * riemann4 g4 p μ σ b c -
         christoffel4 g4 p μ a σ * riemann4 g4 p ρ μ b c -
         christoffel4 g4 p μ a b * riemann4 g4 p ρ σ μ c -
         christoffel4 g4 p μ a c * riemann4 g4 p ρ σ b μ)) =
      (∑ μ : Fin 4,
        (christoffel4 g4 p ρ a μ * riemann4 g4 p μ σ b c -
         christoffel4 g4 p μ a σ * riemann4 g4 p ρ μ b c)) +
      (∑ μ : Fin 4,
        (- christoffel4 g4 p μ a b * riemann4 g4 p ρ σ μ c -
         christoffel4 g4 p μ a c * riemann4 g4 p ρ σ b μ)) := by
    intro a b c
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [hsplit lam α β, hsplit α β lam, hsplit β lam α]
  linarith [htrail_cancel, hrem_zero,
    Finset.sum_add_distrib (s := Finset.univ)
      (f := fun μ : Fin 4 =>
        (pderivE4 lam (Γfn ρ α μ) p * christoffel4 g4 p μ β σ +
          christoffel4 g4 p ρ α μ * pderivE4 lam (Γfn μ β σ) p) -
         (pderivE4 lam (Γfn ρ β μ) p * christoffel4 g4 p μ α σ +
          christoffel4 g4 p ρ β μ * pderivE4 lam (Γfn μ α σ) p))
      (g := fun μ : Fin 4 =>
        christoffel4 g4 p ρ lam μ * riemann4 g4 p μ σ α β -
          christoffel4 g4 p μ lam σ * riemann4 g4 p ρ μ α β),
    Finset.sum_add_distrib (s := Finset.univ)
      (f := fun μ : Fin 4 =>
        (pderivE4 α (Γfn ρ β μ) p * christoffel4 g4 p μ lam σ +
          christoffel4 g4 p ρ β μ * pderivE4 α (Γfn μ lam σ) p) -
         (pderivE4 α (Γfn ρ lam μ) p * christoffel4 g4 p μ β σ +
          christoffel4 g4 p ρ lam μ * pderivE4 α (Γfn μ β σ) p))
      (g := fun μ : Fin 4 =>
        christoffel4 g4 p ρ α μ * riemann4 g4 p μ σ β lam -
          christoffel4 g4 p μ α σ * riemann4 g4 p ρ μ β lam),
    Finset.sum_add_distrib (s := Finset.univ)
      (f := fun μ : Fin 4 =>
        (pderivE4 β (Γfn ρ lam μ) p * christoffel4 g4 p μ α σ +
          christoffel4 g4 p ρ lam μ * pderivE4 β (Γfn μ α σ) p) -
         (pderivE4 β (Γfn ρ α μ) p * christoffel4 g4 p μ lam σ +
          christoffel4 g4 p ρ α μ * pderivE4 β (Γfn μ lam σ) p))
      (g := fun μ : Fin 4 =>
        christoffel4 g4 p ρ β μ * riemann4 g4 p μ σ lam α -
          christoffel4 g4 p μ β σ * riemann4 g4 p ρ μ lam α)]

/-- Metric compatibility `(∇_λ R_cov)_{τσαβ} = ∑_ρ g_{τρ} (∇_λ R)^ρ_{σαβ}`. -/
lemma covDerivRiemannCov4_eq_lowered {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (lam τ σ α β : Fin 4) :
    covDerivRiemannCov4 g4 p lam τ σ α β =
      ∑ ρ : Fin 4, g4 p τ ρ * covDerivRiemann4 g4 p lam ρ σ α β := by
  have hR1 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).2
  let g_fn : Fin 4 → Fin 4 → SpacetimePt4 → ℝ := fun μ ν q => g4 q μ ν
  have hg_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (g_fn μ ν) p :=
    fun μ ν => differentiableAt_of_contDiffOn hU (by decide) (hg4 μ ν) hp
  have hR_diff : ∀ ρ' σ' α' β' : Fin 4, DifferentiableAt ℝ (fun q => riemann4 g4 q ρ' σ' α' β') p :=
    fun ρ' σ' α' β' => differentiableAt_of_contDiffOn hU (by decide) (hR1 ρ' σ' α' β') hp
  have hpderiv_cov :
      pderivE4 lam (fun q => riemannCov4 g4 q τ σ α β) p =
        ∑ ρ : Fin 4,
          (pderivE4 lam (g_fn τ ρ) p * riemann4 g4 p ρ σ α β +
           g4 p τ ρ * pderivE4 lam (fun q => riemann4 g4 q ρ σ α β) p) := by
    change pderivE4 lam (fun q => ∑ ρ : Fin 4, g_fn τ ρ q * riemann4 g4 q ρ σ α β) p = _
    rw [pderivE4_finset_sum Finset.univ fun ρ _ => (hg_diff τ ρ).fun_mul (hR_diff ρ σ α β)]
    refine Finset.sum_congr rfl fun ρ _ => pderivE4_mul (hg_diff τ ρ) (hR_diff ρ σ α β) lam
  unfold covDerivRiemannCov4 covDerivRiemann4
  rw [hpderiv_cov]
  dsimp only [g_fn]
  simp_rw [pderivE4_g4_eq_christoffel4 hU hlor hp lam τ _]
  unfold riemannCov4
  have hgsym : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ :=
    fun μ ν => congrFun (congrFun (hlor.symm p hp).eq ν) μ
  simp only [Fin.sum_univ_four,
    hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
  ring

/-- Second Bianchi identity for `covDerivRiemannCov4` in the last three indices. -/
lemma covDerivRiemannCov4_second_bianchi {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (lam α β μ ν : Fin 4) :
    covDerivRiemannCov4 g4 p lam α β μ ν +
      covDerivRiemannCov4 g4 p μ α β ν lam +
      covDerivRiemannCov4 g4 p ν α β lam μ = 0 := by
  rw [covDerivRiemannCov4_eq_lowered hU hg4 hlor hp lam α β μ ν,
    covDerivRiemannCov4_eq_lowered hU hg4 hlor hp μ α β ν lam,
    covDerivRiemannCov4_eq_lowered hU hg4 hlor hp ν α β lam μ,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  have hb := covDerivRiemann4_second_bianchi hU hg4 hlor hp lam ρ β μ ν
  calc g4 p α ρ * covDerivRiemann4 g4 p lam ρ β μ ν +
        g4 p α ρ * covDerivRiemann4 g4 p μ ρ β ν lam +
        g4 p α ρ * covDerivRiemann4 g4 p ν ρ β lam μ
      = g4 p α ρ * (covDerivRiemann4 g4 p lam ρ β μ ν +
          covDerivRiemann4 g4 p μ ρ β ν lam +
          covDerivRiemann4 g4 p ν ρ β lam μ) := by ring
    _ = 0 := by rw [hb, mul_zero]

lemma covDerivRiemannCov4_pair_symm {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (lam α β μ ν : Fin 4) :
    covDerivRiemannCov4 g4 p lam α β μ ν = covDerivRiemannCov4 g4 p lam μ ν α β := by
  have hpderiv_eq :
      pderivE4 lam (fun q => riemannCov4 g4 q α β μ ν) p =
        pderivE4 lam (fun q => riemannCov4 g4 q μ ν α β) p := by
    have hev : (fun q => riemannCov4 g4 q α β μ ν) =ᶠ[nhds p]
        (fun q => riemannCov4 g4 q μ ν α β) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact riemannCov4_pair_symm hU hg4 hlor hq α β μ ν
    exact congrArg (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 lam)) hev.fderiv_eq
  unfold covDerivRiemannCov4
  rw [hpderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [riemannCov4_pair_symm hU hg4 hlor hp κ β μ ν,
    riemannCov4_pair_symm hU hg4 hlor hp α κ μ ν,
    riemannCov4_pair_symm hU hg4 hlor hp α β κ ν,
    riemannCov4_pair_symm hU hg4 hlor hp α β μ κ]
  ring

lemma covDerivRiemannCov4_skew_right (g4 : Sym2Field4) (p : SpacetimePt4)
    (lam α β μ ν : Fin 4) :
    covDerivRiemannCov4 g4 p lam α β μ ν = - covDerivRiemannCov4 g4 p lam α β ν μ := by
  have hpderiv_neg :
      pderivE4 lam (fun q => riemannCov4 g4 q α β μ ν) p =
        - pderivE4 lam (fun q => riemannCov4 g4 q α β ν μ) p := by
    have hfn : (fun q => riemannCov4 g4 q α β μ ν) =
        fun q => (-1 : ℝ) * riemannCov4 g4 q α β ν μ := by
      ext q
      rw [riemannCov4_skew_right g4 q α β μ ν]
      ring
    rw [hfn, pderivE4_const_mul]
    ring
  unfold covDerivRiemannCov4
  rw [hpderiv_neg]
  have hsum :
      (∑ κ : Fin 4,
        (christoffel4 g4 p κ lam α * riemannCov4 g4 p κ β μ ν +
         christoffel4 g4 p κ lam β * riemannCov4 g4 p α κ μ ν +
         christoffel4 g4 p κ lam μ * riemannCov4 g4 p α β κ ν +
         christoffel4 g4 p κ lam ν * riemannCov4 g4 p α β μ κ)) =
      -(∑ κ : Fin 4,
        (christoffel4 g4 p κ lam α * riemannCov4 g4 p κ β ν μ +
         christoffel4 g4 p κ lam β * riemannCov4 g4 p α κ ν μ +
         christoffel4 g4 p κ lam ν * riemannCov4 g4 p α β κ μ +
         christoffel4 g4 p κ lam μ * riemannCov4 g4 p α β ν κ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [riemannCov4_skew_right g4 p κ β μ ν,
      riemannCov4_skew_right g4 p α κ μ ν,
      riemannCov4_skew_right g4 p α β κ ν,
      riemannCov4_skew_right g4 p α β μ κ]
    ring
  rw [hsum]
  ring

/-- **Contracted Vacuum Bianchi Identity**:
If `Ric^{(4)}(g^{(4)}) = 0` on open `U`, then `g^{λμ} (∇_λ R_cov)_{αβμν} = 0` everywhere on `U`. -/
lemma covDerivRiemannCov4_vacuum_div_zero {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (α β ν : Fin 4) :
    ∑ lam : Fin 4, ∑ μ : Fin 4,
      (g4 p)⁻¹ lam μ * covDerivRiemannCov4 g4 p lam α β μ ν = 0 := by
  have hlor := hvac.lorentzian
  have hId := (g4_mul_inv_of_lorentzian hlor hp).2.1
  have hpair :
      (∑ lam : Fin 4, ∑ μ : Fin 4,
        (g4 p)⁻¹ lam μ * covDerivRiemannCov4 g4 p lam α β μ ν) =
      ∑ lam : Fin 4, ∑ μ : Fin 4,
        (g4 p)⁻¹ lam μ * covDerivRiemannCov4 g4 p lam μ ν α β := by
    refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [covDerivRiemannCov4_pair_symm hU hg4 hlor hp lam α β μ ν]
  rw [hpair]
  have hcontract_R :
      (∑ lam : Fin 4, ∑ μ : Fin 4,
        (g4 p)⁻¹ lam μ * covDerivRiemannCov4 g4 p lam μ ν α β) =
      ∑ lam : Fin 4, covDerivRiemann4 g4 p lam lam ν α β := by
    simp_rw [covDerivRiemannCov4_eq_lowered hU hg4 hlor hp _ _ ν α β]
    have h1 :
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (g4 p)⁻¹ lam μ * ∑ ρ : Fin 4, g4 p μ ρ * covDerivRiemann4 g4 p lam ρ ν α β) =
        ∑ lam : Fin 4, ∑ ρ : Fin 4,
          (∑ μ : Fin 4, (g4 p)⁻¹ lam μ * g4 p μ ρ) * covDerivRiemann4 g4 p lam ρ ν α β := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h1]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hdelta : ∀ ρ : Fin 4,
        (∑ μ : Fin 4, (g4 p)⁻¹ lam μ * g4 p μ ρ) = if lam = ρ then 1 else 0 :=
      fun ρ => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId lam) ρ
    simp_rw [hdelta]
    simp
  rw [hcontract_R]
  have hb_sum :
      (∑ lam : Fin 4, covDerivRiemann4 g4 p lam lam ν α β) +
      (∑ lam : Fin 4, covDerivRiemann4 g4 p α lam ν β lam) +
      (∑ lam : Fin 4, covDerivRiemann4 g4 p β lam ν lam α) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun lam _ =>
      covDerivRiemann4_second_bianchi hU hg4 hlor hp lam lam ν α β
  have hR1 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).2
  have hR_diff : ∀ ρ' σ' α' β' : Fin 4, DifferentiableAt ℝ (fun q => riemann4 g4 q ρ' σ' α' β') p :=
    fun ρ' σ' α' β' => differentiableAt_of_contDiffOn hU (by decide) (hR1 ρ' σ' α' β') hp
  have hric_cov0 : ∀ (γ δ : Fin 4),
      ∑ lam : Fin 4, covDerivRiemann4 g4 p γ lam ν δ lam = 0 := by
    intro γ δ
    have hpderiv_ric0 : pderivE4 γ (fun q => ∑ lam : Fin 4, riemann4 g4 q lam ν lam δ) p = 0 := by
      have hev : (fun q => ∑ lam : Fin 4, riemann4 g4 q lam ν lam δ) =ᶠ[nhds p] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact hvac.ricci_eq_zero q hq ν δ
      unfold pderivE4
      rw [hev.fderiv_eq]
      simp [fderiv_const_apply]
    rw [pderivE4_finset_sum Finset.univ fun lam _ => hR_diff lam ν lam δ] at hpderiv_ric0
    have hpderiv_skew :
        (∑ lam : Fin 4, pderivE4 γ (fun q => riemann4 g4 q lam ν δ lam) p) = 0 := by
      have hneg : ∀ lam : Fin 4,
          pderivE4 γ (fun q => riemann4 g4 q lam ν δ lam) p =
            - pderivE4 γ (fun q => riemann4 g4 q lam ν lam δ) p := by
        intro lam
        have hfn : (fun q => riemann4 g4 q lam ν δ lam) =
            fun q => (-1 : ℝ) * riemann4 g4 q lam ν lam δ := by
          ext q; rw [riemann4_skew_right g4 q lam ν δ lam]; ring
        rw [hfn, pderivE4_const_mul]; ring
      simp_rw [hneg, Finset.sum_neg_distrib, hpderiv_ric0, neg_zero]
    unfold covDerivRiemann4
    rw [Finset.sum_add_distrib, hpderiv_skew, zero_add]
    have hric_at_p : ∀ a b : Fin 4, ∑ lam : Fin 4, riemann4 g4 p lam a lam b = 0 :=
      fun a b => hvac.ricci_eq_zero p hp a b
    have hskew : ∀ a b c d : Fin 4, riemann4 g4 p a b c d = - riemann4 g4 p a b d c :=
      fun a b c d => riemann4_skew_right g4 p a b c d
    have hcancel_14 :
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (christoffel4 g4 p lam γ μ * riemann4 g4 p μ ν δ lam -
           christoffel4 g4 p μ γ lam * riemann4 g4 p lam ν δ μ)) = 0 := by
      simp only [Fin.sum_univ_four]
      ring
    have hmid_23 :
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (- christoffel4 g4 p μ γ ν * riemann4 g4 p lam μ δ lam -
           christoffel4 g4 p μ γ δ * riemann4 g4 p lam ν μ lam)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have h1 : (∑ lam : Fin 4, riemann4 g4 p lam μ δ lam) = 0 := by
        simp_rw [hskew _ μ δ _, Finset.sum_neg_distrib, hric_at_p μ δ, neg_zero]
      have h2 : (∑ lam : Fin 4, riemann4 g4 p lam ν μ lam) = 0 := by
        simp_rw [hskew _ ν μ _, Finset.sum_neg_distrib, hric_at_p ν μ, neg_zero]
      have hsplit_μ :
          (∑ lam : Fin 4,
            (- christoffel4 g4 p μ γ ν * riemann4 g4 p lam μ δ lam -
             christoffel4 g4 p μ γ δ * riemann4 g4 p lam ν μ lam)) =
          - christoffel4 g4 p μ γ ν * (∑ lam : Fin 4, riemann4 g4 p lam μ δ lam) -
          christoffel4 g4 p μ γ δ * (∑ lam : Fin 4, riemann4 g4 p lam ν μ lam) := by
        simp only [Fin.sum_univ_four]
        ring
      rw [hsplit_μ, h1, h2]
      ring
    have htot :
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (christoffel4 g4 p lam γ μ * riemann4 g4 p μ ν δ lam -
           christoffel4 g4 p μ γ ν * riemann4 g4 p lam μ δ lam -
           christoffel4 g4 p μ γ δ * riemann4 g4 p lam ν μ lam -
           christoffel4 g4 p μ γ lam * riemann4 g4 p lam ν δ μ)) =
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (christoffel4 g4 p lam γ μ * riemann4 g4 p μ ν δ lam -
           christoffel4 g4 p μ γ lam * riemann4 g4 p lam ν δ μ)) +
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (- christoffel4 g4 p μ γ ν * riemann4 g4 p lam μ δ lam -
           christoffel4 g4 p μ γ δ * riemann4 g4 p lam ν μ lam)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [htot, hcancel_14, hmid_23, add_zero]
  have hterm3 :
      (∑ lam : Fin 4, covDerivRiemann4 g4 p β lam ν lam α) =
      -(∑ lam : Fin 4, covDerivRiemann4 g4 p β lam ν α lam) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hp_neg :
        pderivE4 β (fun q => riemann4 g4 q lam ν lam α) p =
          - pderivE4 β (fun q => riemann4 g4 q lam ν α lam) p := by
      have hfn : (fun q => riemann4 g4 q lam ν lam α) =
          fun q => (-1 : ℝ) * riemann4 g4 q lam ν α lam := by
        ext q; rw [riemann4_skew_right g4 q lam ν lam α]; ring
      rw [hfn, pderivE4_const_mul]; ring
    unfold covDerivRiemann4
    rw [hp_neg]
    have hs : ∀ μ : Fin 4,
        riemann4 g4 p μ ν lam α = - riemann4 g4 p μ ν α lam ∧
        riemann4 g4 p lam μ lam α = - riemann4 g4 p lam μ α lam ∧
        riemann4 g4 p lam ν μ α = - riemann4 g4 p lam ν α μ ∧
        riemann4 g4 p lam ν lam μ = - riemann4 g4 p lam ν μ lam :=
      fun μ => ⟨riemann4_skew_right g4 p μ ν lam α,
        riemann4_skew_right g4 p lam μ lam α,
        riemann4_skew_right g4 p lam ν μ α,
        riemann4_skew_right g4 p lam ν lam μ⟩
    have hsum_neg :
        (∑ μ : Fin 4,
          (christoffel4 g4 p lam β μ * riemann4 g4 p μ ν lam α -
           christoffel4 g4 p μ β ν * riemann4 g4 p lam μ lam α -
           christoffel4 g4 p μ β lam * riemann4 g4 p lam ν μ α -
           christoffel4 g4 p μ β α * riemann4 g4 p lam ν lam μ)) =
        -(∑ μ : Fin 4,
          (christoffel4 g4 p lam β μ * riemann4 g4 p μ ν α lam -
           christoffel4 g4 p μ β ν * riemann4 g4 p lam μ α lam -
           christoffel4 g4 p μ β α * riemann4 g4 p lam ν μ lam -
           christoffel4 g4 p μ β lam * riemann4 g4 p lam ν α μ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [(hs μ).1, (hs μ).2.1, (hs μ).2.2.1, (hs μ).2.2.2]
      ring
    rw [hsum_neg]
    ring
  rw [hric_cov0 α β, hterm3, hric_cov0 β α, neg_zero, add_zero, add_zero] at hb_sum
  exact hb_sum

/-! #### Observer unit timelike vector, positive-definite metric `h^{αβ}`, and Bel–Robinson current -/

/-- Future-directed gradient vector field `T_time(p)^μ = - ∑_ν g^{μν}(p) ∂_ν τ(p)`. -/
def timeGradVec4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p : SpacetimePt4) (μ : Fin 4) : ℝ :=
  - ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p

/-- Lorentzian norm `κ(p) = √(- g^{-1}(dτ, dτ)(p)) > 0` of `dτ`. -/
def timeGradNorm4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p : SpacetimePt4) : ℝ :=
  Real.sqrt (- ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p)

/-- Unit future-directed observer vector `u(p)^μ = T_time(p)^μ / κ(p)`. -/
def observerU4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p : SpacetimePt4) (μ : Fin 4) : ℝ :=
  timeGradVec4 g4 τ p μ / timeGradNorm4 g4 τ p

/-- Dual-free positive-definite observer inverse metric `h^{αβ}(p) = g^{αβ}(p) + 2 u^α(p) u^β(p)`. -/
def observerHInv4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p : SpacetimePt4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β => (g4 p)⁻¹ α β + 2 * observerU4 g4 τ p α * observerU4 g4 τ p β

/-- Dual-free positive-definite observer covariant metric
`h_{αβ}(p) = g_{αβ}(p) + (2 / κ(p)²) ∂_α τ(p) ∂_β τ(p)`. -/
def observerHCov4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p : SpacetimePt4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β =>
    g4 p α β + (2 / (timeGradNorm4 g4 τ p) ^ 2) * pderivE4 α τ p * pderivE4 β τ p

lemma observerU4_identities {g4 : Sym2Field4} {U : Set SpacetimePt4} {τ : SpacetimePt4 → ℝ}
    (hlor : IsLorentzianMetric4 g4 U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {p : SpacetimePt4} (hp : p ∈ U) :
    0 < timeGradNorm4 g4 τ p ∧
    (∑ α : Fin 4, observerU4 g4 τ p α * pderivE4 α τ p = timeGradNorm4 g4 τ p) ∧
    (∀ α : Fin 4, ∑ β : Fin 4, g4 p α β * observerU4 g4 τ p β =
      - pderivE4 α τ p / timeGradNorm4 g4 τ p) ∧
    (∑ α : Fin 4, ∑ β : Fin 4, g4 p α β * observerU4 g4 τ p α * observerU4 g4 τ p β = -1) ∧
    observerHCov4 g4 τ p * observerHInv4 g4 τ p = 1 := by
  let S : ℝ := - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p
  have hS_pos : 0 < S := neg_pos.mpr (htimelike p hp)
  have hκ_pos : 0 < timeGradNorm4 g4 τ p := Real.sqrt_pos.mpr hS_pos
  have hκ_ne : timeGradNorm4 g4 τ p ≠ 0 := ne_of_gt hκ_pos
  have hκ_sq : (timeGradNorm4 g4 τ p) ^ 2 = S := Real.sq_sqrt (le_of_lt hS_pos)
  have hmul := (g4_mul_inv_of_lorentzian hlor hp).1
  have hudτ : ∑ α : Fin 4, observerU4 g4 τ p α * pderivE4 α τ p = timeGradNorm4 g4 τ p := by
    unfold observerU4 timeGradVec4
    have h1 :
        (∑ α : Fin 4, (- ∑ ν : Fin 4, (g4 p)⁻¹ α ν * pderivE4 ν τ p) / timeGradNorm4 g4 τ p *
          pderivE4 α τ p) = S / timeGradNorm4 g4 τ p := by
      dsimp [S]
      simp only [Fin.sum_univ_four]
      ring
    rw [h1, ← hκ_sq]
    field_simp [hκ_ne]
  have hgu : ∀ α : Fin 4, ∑ β : Fin 4, g4 p α β * observerU4 g4 τ p β =
      - pderivE4 α τ p / timeGradNorm4 g4 τ p := by
    intro α
    unfold observerU4 timeGradVec4
    have h1 :
        (∑ β : Fin 4, g4 p α β * ((- ∑ ν : Fin 4, (g4 p)⁻¹ β ν * pderivE4 ν τ p) /
          timeGradNorm4 g4 τ p)) =
        - (∑ ν : Fin 4, (∑ β : Fin 4, g4 p α β * (g4 p)⁻¹ β ν) * pderivE4 ν τ p) /
          timeGradNorm4 g4 τ p := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h1]
    have hdelta : ∀ ν : Fin 4,
        (∑ β : Fin 4, g4 p α β * (g4 p)⁻¹ β ν) = if α = ν then 1 else 0 :=
      fun ν => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul α) ν
    simp_rw [hdelta]
    simp
  have huu :
      ∑ α : Fin 4, ∑ β : Fin 4, g4 p α β * observerU4 g4 τ p α * observerU4 g4 τ p β = -1 := by
    have h1 :
        (∑ α : Fin 4, ∑ β : Fin 4, g4 p α β * observerU4 g4 τ p α * observerU4 g4 τ p β) =
        ∑ α : Fin 4, observerU4 g4 τ p α * (∑ β : Fin 4, g4 p α β * observerU4 g4 τ p β) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h1]
    simp_rw [hgu]
    have h2 :
        (∑ α : Fin 4, observerU4 g4 τ p α * (- pderivE4 α τ p / timeGradNorm4 g4 τ p)) =
        - (∑ α : Fin 4, observerU4 g4 τ p α * pderivE4 α τ p) / timeGradNorm4 g4 τ p := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h2, hudτ]
    field_simp [hκ_ne]
  refine ⟨hκ_pos, hudτ, hgu, huu, ?_⟩
  ext α β
  rw [Matrix.mul_apply]
  simp only [observerHCov4, observerHInv4, Matrix.of_apply]
  have hd_g : (∑ γ : Fin 4, g4 p α γ * (g4 p)⁻¹ γ β) = if α = β then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul α) β
  have hg_u : (∑ γ : Fin 4, g4 p α γ * observerU4 g4 τ p γ) =
      - pderivE4 α τ p / timeGradNorm4 g4 τ p := hgu α
  have hdτ_ginv :
      (∑ γ : Fin 4, pderivE4 γ τ p * (g4 p)⁻¹ γ β) =
        - timeGradNorm4 g4 τ p * observerU4 g4 τ p β := by
    have hginv_sym : ∀ c d : Fin 4, (g4 p)⁻¹ c d = (g4 p)⁻¹ d c :=
      fun c d => congrFun (congrFun (g4_mul_inv_of_lorentzian hlor hp).2.2.eq d) c
    unfold observerU4 timeGradVec4
    have h2 :
        (∑ γ : Fin 4, pderivE4 γ τ p * (g4 p)⁻¹ γ β) =
        ∑ γ : Fin 4, (g4 p)⁻¹ β γ * pderivE4 γ τ p := by
      refine Finset.sum_congr rfl fun γ _ => by rw [hginv_sym γ β]; ring
    rw [h2]
    field_simp [hκ_ne]
  have hexp :
      (∑ γ : Fin 4,
        (g4 p α γ + 2 / (timeGradNorm4 g4 τ p) ^ 2 * pderivE4 α τ p * pderivE4 γ τ p) *
        ((g4 p)⁻¹ γ β + 2 * observerU4 g4 τ p γ * observerU4 g4 τ p β)) =
      (∑ γ : Fin 4, g4 p α γ * (g4 p)⁻¹ γ β) +
      2 * (∑ γ : Fin 4, g4 p α γ * observerU4 g4 τ p γ) * observerU4 g4 τ p β +
      (2 / (timeGradNorm4 g4 τ p) ^ 2) * pderivE4 α τ p *
        (∑ γ : Fin 4, pderivE4 γ τ p * (g4 p)⁻¹ γ β) +
      (4 / (timeGradNorm4 g4 τ p) ^ 2) * pderivE4 α τ p *
        (∑ γ : Fin 4, observerU4 g4 τ p γ * pderivE4 γ τ p) * observerU4 g4 τ p β := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hexp, hd_g, hg_u, hdτ_ginv, hudτ, Matrix.one_apply]
  field_simp [hκ_ne]
  ring

/-- Dimension-counting positivity of `g4` on `u(p)^⊥` and positive-definiteness of `observerHCov4`
and `observerHInv4`. -/
lemma observerH_posDef {g4 : Sym2Field4} {U : Set SpacetimePt4} {τ : SpacetimePt4 → ℝ}
    (hlor : IsLorentzianMetric4 g4 U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {p : SpacetimePt4} (hp : p ∈ U) :
    (observerHCov4 g4 τ p).PosDef ∧ (observerHInv4 g4 τ p).PosDef := by
  obtain ⟨hκ_pos, hudτ, hgu, huu, hmul_one⟩ := observerU4_identities hlor htimelike hp
  have hκ_ne : timeGradNorm4 g4 τ p ≠ 0 := ne_of_gt hκ_pos
  obtain ⟨E, hE_pos⟩ := hlor.spatial_posDef p hp
  have hgsym := hlor.symm p hp
  let gm : Fin 4 → Fin 4 → ℝ := fun a b => g4 p a b
  have hgsym_fn : ∀ a b : Fin 4, gm a b = gm b a :=
    fun a b => congrFun (congrFun hgsym.eq b) a
  have hgu_gm : ∀ α : Fin 4,
      ∑ β : Fin 4, gm α β * observerU4 g4 τ p β =
        - pderivE4 α τ p / timeGradNorm4 g4 τ p := hgu
  have hperp_pos : ∀ v : Fin 4 → ℝ, v ≠ 0 →
      (∑ α : Fin 4, v α * pderivE4 α τ p) = 0 →
      0 < dotProduct v ((g4 p).mulVec v) := by
    intro v hv_ne hv_perp
    by_contra hnot_pos
    have hle0 : dotProduct v ((g4 p).mulVec v) ≤ 0 := le_of_not_gt hnot_pos
    let u_vec : Fin 4 → ℝ := observerU4 g4 τ p
    let φ1 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun c => c 0 • v + c 1 • u_vec
        map_add' := fun c1 c2 => by ext α; simp; ring
        map_smul' := fun r c => by ext α; simp; ring }
    have hφ1_inj : Function.Injective φ1 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hcz : c 0 • v + c 1 • u_vec = 0 := hc
      have hdτ_c : ∑ α : Fin 4, (c 0 * v α + c 1 * u_vec α) * pderivE4 α τ p = 0 := by
        have hpt : ∀ α : Fin 4, c 0 * v α + c 1 * u_vec α = 0 := by
          intro α
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcz α
        simp [hpt]
      have hdτ_exp :
          (∑ α : Fin 4, (c 0 * v α + c 1 * u_vec α) * pderivE4 α τ p) =
          c 0 * (∑ α : Fin 4, v α * pderivE4 α τ p) +
          c 1 * (∑ α : Fin 4, u_vec α * pderivE4 α τ p) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hdτ_exp, hv_perp, hudτ, mul_zero, zero_add] at hdτ_c
      have hc1 : c 1 = 0 := (mul_eq_zero.mp hdτ_c).resolve_right hκ_ne
      rw [hc1, zero_smul, add_zero] at hcz
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hcz).resolve_right hv_ne
      ext i; fin_cases i <;> assumption
    let φ2 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := E.mulVecLin
    have hφ2_inj : Function.Injective φ2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hw_ne
      have hpos_w : 0 < dotProduct w ((Eᵀ * g4 p * E).mulVec w) := by
        simpa [star_trivial] using hE_pos.dotProduct_mulVec_pos hw_ne
      have hEw : E.mulVec w = 0 := hw
      have hzero_w : dotProduct w ((Eᵀ * g4 p * E).mulVec w) = 0 := by
        have h1 : (Eᵀ * g4 p * E).mulVec w = (Eᵀ * g4 p).mulVec (E.mulVec w) := by
          rw [Matrix.mulVec_mulVec]
        rw [h1, hEw, Matrix.mulVec_zero, dotProduct_zero]
      linarith
    let S1 : Submodule ℝ (Fin 4 → ℝ) := LinearMap.range φ1
    let S2 : Submodule ℝ (Fin 4 → ℝ) := LinearMap.range φ2
    have hr1 : Module.finrank ℝ S1 = 2 := by
      rw [LinearMap.finrank_range_of_inj hφ1_inj, Module.finrank_fin_fun]
    have hr2 : Module.finrank ℝ S2 = 3 := by
      rw [LinearMap.finrank_range_of_inj hφ2_inj, Module.finrank_fin_fun]
    have hsum_rk := Submodule.finrank_sup_add_finrank_inf_eq S1 S2
    have hsup_le : Module.finrank ℝ (↥(S1 ⊔ S2)) ≤ 4 := by
      have h := Submodule.finrank_le (S1 ⊔ S2)
      rwa [Module.finrank_fin_fun] at h
    have hinf_pos : 0 < Module.finrank ℝ (↥(S1 ⊓ S2)) := by omega
    have hinf_ne : S1 ⊓ S2 ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hinf_pos
      omega
    rw [Submodule.ne_bot_iff] at hinf_ne
    obtain ⟨z, ⟨hz1, hz2⟩, hz_ne⟩ := hinf_ne
    obtain ⟨c, rfl⟩ := hz1
    obtain ⟨w, hw_eq⟩ := hz2
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hz_ne
      rw [← hw_eq, hw0, map_zero]
    have hz_pos : 0 < dotProduct (φ1 c) ((g4 p).mulVec (φ1 c)) := by
      rw [← hw_eq]
      have hpos_w : 0 < dotProduct w ((Eᵀ * g4 p * E).mulVec w) := by
        simpa [star_trivial] using hE_pos.dotProduct_mulVec_pos hw_ne
      have heq_quad :
          dotProduct w ((Eᵀ * g4 p * E).mulVec w) =
            dotProduct (φ2 w) ((g4 p).mulVec (φ2 w)) := by
        dsimp [φ2]
        let Em : Fin 4 → Fin 3 → ℝ := fun a i => E a i
        change (∑ i : Fin 3, w i * ∑ j : Fin 3, (∑ β : Fin 4, (∑ α : Fin 4, Em α i * gm α β) * Em β j) * w j) =
          ∑ α : Fin 4, (∑ i : Fin 3, Em α i * w i) * (∑ β : Fin 4, gm α β * (∑ j : Fin 3, Em β j * w j))
        simp only [Fin.sum_univ_three, Fin.sum_univ_four]
        ring
      rwa [← heq_quad]
    have hz_nonpos : dotProduct (φ1 c) ((g4 p).mulVec (φ1 c)) ≤ 0 := by
      have hvu0 : ∑ α : Fin 4, ∑ β : Fin 4, gm α β * v α * u_vec β = 0 := by
        have h1 :
            (∑ α : Fin 4, ∑ β : Fin 4, gm α β * v α * u_vec β) =
            ∑ α : Fin 4, v α * (∑ β : Fin 4, gm α β * observerU4 g4 τ p β) := by
          dsimp [u_vec]; simp only [Fin.sum_univ_four]; ring
        rw [h1]
        simp_rw [hgu_gm]
        have h2 :
            (∑ α : Fin 4, v α * (- pderivE4 α τ p / timeGradNorm4 g4 τ p)) =
            - (∑ α : Fin 4, v α * pderivE4 α τ p) / timeGradNorm4 g4 τ p := by
          simp only [Fin.sum_univ_four]; ring
        rw [h2, hv_perp, neg_zero, zero_div]
      have hexp :
          dotProduct (φ1 c) ((g4 p).mulVec (φ1 c)) =
            (c 0) ^ 2 * dotProduct v ((g4 p).mulVec v) +
            2 * (c 0) * (c 1) * (∑ α : Fin 4, ∑ β : Fin 4, gm α β * v α * u_vec β) +
            (c 1) ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, g4 p α β * u_vec α * u_vec β) := by
        change (∑ α : Fin 4, (c 0 * v α + c 1 * u_vec α) *
          (∑ β : Fin 4, gm α β * (c 0 * v β + c 1 * u_vec β))) =
          (c 0) ^ 2 * (∑ α : Fin 4, v α * (∑ β : Fin 4, gm α β * v β)) +
          2 * (c 0) * (c 1) * (∑ α : Fin 4, ∑ β : Fin 4, gm α β * v α * u_vec β) +
          (c 1) ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, gm α β * u_vec α * u_vec β)
        simp only [Fin.sum_univ_four,
          hgsym_fn 1 0, hgsym_fn 2 0, hgsym_fn 3 0, hgsym_fn 2 1, hgsym_fn 3 1, hgsym_fn 3 2]
        ring
      rw [hexp, hvu0, huu]
      nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    linarith
  have hHCov_herm : (observerHCov4 g4 τ p).IsHermitian := by
    ext α β
    simp only [Matrix.conjTranspose_apply, star_trivial, observerHCov4, Matrix.of_apply]
    change gm β α + 2 / (timeGradNorm4 g4 τ p) ^ 2 * pderivE4 β τ p * pderivE4 α τ p =
      gm α β + 2 / (timeGradNorm4 g4 τ p) ^ 2 * pderivE4 α τ p * pderivE4 β τ p
    rw [hgsym_fn β α]; ring
  have hHCov_pos : (observerHCov4 g4 τ p).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHCov_herm fun v hv_ne => ?_
    simp only [star_trivial]
    let c_u : ℝ := (∑ α : Fin 4, v α * pderivE4 α τ p) / timeGradNorm4 g4 τ p
    let v_perp : Fin 4 → ℝ := fun α => v α - c_u * observerU4 g4 τ p α
    have hv_perp_orth : ∑ α : Fin 4, v_perp α * pderivE4 α τ p = 0 := by
      have h1 :
          (∑ α : Fin 4, v_perp α * pderivE4 α τ p) =
          (∑ α : Fin 4, v α * pderivE4 α τ p) -
            c_u * (∑ α : Fin 4, observerU4 g4 τ p α * pderivE4 α τ p) := by
        dsimp [v_perp]; simp only [Fin.sum_univ_four]; ring
      rw [h1, hudτ]
      dsimp [c_u]
      rw [div_mul_cancel₀ _ hκ_ne, sub_self]
    have hvp_u : ∑ α : Fin 4, ∑ β : Fin 4, gm α β * v_perp α * observerU4 g4 τ p β = 0 := by
      have h1 :
          (∑ α : Fin 4, ∑ β : Fin 4, gm α β * v_perp α * observerU4 g4 τ p β) =
          ∑ α : Fin 4, v_perp α * (∑ β : Fin 4, gm α β * observerU4 g4 τ p β) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]; simp_rw [hgu_gm]
      have h2 :
          (∑ α : Fin 4, v_perp α * (- pderivE4 α τ p / timeGradNorm4 g4 τ p)) =
          - (∑ α : Fin 4, v_perp α * pderivE4 α τ p) / timeGradNorm4 g4 τ p := by
        simp only [Fin.sum_univ_four]; ring
      rw [h2, hv_perp_orth, neg_zero, zero_div]
    have hv_eq : v = fun α => v_perp α + c_u * observerU4 g4 τ p α := by
      ext α; dsimp [v_perp]; ring
    have hg_v :
        dotProduct v ((g4 p).mulVec v) =
          dotProduct v_perp ((g4 p).mulVec v_perp) - c_u ^ 2 := by
      have h1 :
          dotProduct v ((g4 p).mulVec v) =
            dotProduct v_perp ((g4 p).mulVec v_perp) +
            2 * c_u * (∑ α : Fin 4, ∑ β : Fin 4, gm α β * v_perp α * observerU4 g4 τ p β) +
            c_u ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, g4 p α β * observerU4 g4 τ p α *
              observerU4 g4 τ p β) := by
        change (∑ α : Fin 4, v α * ∑ β : Fin 4, gm α β * v β) =
          (∑ α : Fin 4, v_perp α * ∑ β : Fin 4, gm α β * v_perp β) +
          2 * c_u * (∑ α : Fin 4, ∑ β : Fin 4, gm α β * v_perp α * observerU4 g4 τ p β) +
          c_u ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, gm α β * observerU4 g4 τ p α * observerU4 g4 τ p β)
        conv_lhs => rw [hv_eq]
        simp only [Fin.sum_univ_four,
          hgsym_fn 1 0, hgsym_fn 2 0, hgsym_fn 3 0, hgsym_fn 2 1, hgsym_fn 3 1, hgsym_fn 3 2]
        ring
      rw [h1, hvp_u, huu]
      ring
    have hH_v :
        dotProduct v ((observerHCov4 g4 τ p).mulVec v) =
          dotProduct v ((g4 p).mulVec v) + 2 * c_u ^ 2 := by
      dsimp [c_u]
      simp only [dotProduct, Matrix.mulVec, observerHCov4, Matrix.of_apply, Fin.sum_univ_four]
      field_simp [hκ_ne]
      ring
    rw [hH_v, hg_v]
    have hsum_eq :
        dotProduct v_perp ((g4 p).mulVec v_perp) - c_u ^ 2 + 2 * c_u ^ 2 =
          dotProduct v_perp ((g4 p).mulVec v_perp) + c_u ^ 2 := by ring
    rw [hsum_eq]
    by_cases hvp0 : v_perp = 0
    · have hcu_ne : c_u ≠ 0 := by
        intro hc0
        apply hv_ne
        rw [hv_eq, hvp0, hc0]
        ext α; simp
      have hvp_quad0 : dotProduct v_perp ((g4 p).mulVec v_perp) = 0 := by simp [hvp0]
      rw [hvp_quad0, zero_add]
      exact sq_pos_of_ne_zero hcu_ne
    · have h1 := hperp_pos v_perp hvp0 hv_perp_orth
      nlinarith [sq_nonneg c_u]
  refine ⟨hHCov_pos, ?_⟩
  have hinv_eq : (observerHCov4 g4 τ p)⁻¹ = observerHInv4 g4 τ p := by
    have hu : IsUnit (observerHCov4 g4 τ p).det :=
      isUnit_iff_ne_zero.mpr (ne_of_gt hHCov_pos.det_pos)
    calc (observerHCov4 g4 τ p)⁻¹
        = (observerHCov4 g4 τ p)⁻¹ * (observerHCov4 g4 τ p * observerHInv4 g4 τ p) := by
          rw [hmul_one, Matrix.mul_one]
      _ = ((observerHCov4 g4 τ p)⁻¹ * observerHCov4 g4 τ p) * observerHInv4 g4 τ p := by
          simp only [Matrix.mul_assoc]
      _ = observerHInv4 g4 τ p := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [← hinv_eq]
  exact Matrix.posDef_inv_iff.mpr hHCov_pos

/-- Spectral square-root factorization `H = L * Lᵀ` with invertible `L` for any positive-definite
`4 × 4` real matrix `H`. -/
lemma posDef_exists_mul_transpose_self4 {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : H.PosDef) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, H = L * Lᵀ ∧ IsUnit L.det := by
  let U : Matrix (Fin 4) (Fin 4) ℝ := (hH.1.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  let Dsqrt : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal fun i : Fin 4 => Real.sqrt (hH.1.eigenvalues i)
  let L : Matrix (Fin 4) (Fin 4) ℝ := U * Dsqrt
  have hspec := hH.1.spectral_theorem
  have hspec' : H = U * Matrix.diagonal (hH.1.eigenvalues) * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
  have hD_sq : Dsqrt * Dsqrtᵀ = Matrix.diagonal (hH.1.eigenvalues) := by
    dsimp [Dsqrt]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (le_of_lt (hH.eigenvalues_pos i))
  have hLL : L * Lᵀ = H := by
    dsimp [L]
    rw [Matrix.transpose_mul]
    calc U * Dsqrt * (Dsqrtᵀ * Uᵀ)
        = U * (Dsqrt * Dsqrtᵀ) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (hH.1.eigenvalues) * Uᵀ := by rw [hD_sq]
      _ = H := hspec'.symm
  have hdet_ne : L.det ≠ 0 := by
    intro h0
    have hd : H.det = 0 := by
      rw [← hLL, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
    exact (ne_of_gt hH.det_pos) hd
  exact ⟨L, hLL.symm, isUnit_iff_ne_zero.mpr hdet_ne⟩

/-- Symmetrized bilinear Maxwell stress-energy tensor `T_sym^λ_ρ(F, G)` for two `2`-forms `F, G`. -/
def maxwellStress4 (g4 : Sym2Field4) (p : SpacetimePt4)
    (F G : Fin 4 → Fin 4 → ℝ) (lam ρ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
      (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * G ρ σ + G μ ν * F ρ σ)) -
  (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
      (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * G κ σ)

/-- Dual-free Maxwell-type Bel–Robinson energy current
`J^λ(p) = - ∑_{α,α',β,β',ρ} h^{αα'}(p) h^{ββ'}(p) u^ρ(p) T_sym^λ_ρ(R_{αβ··}, R_{α'β'··})`. -/
def belRobinsonCurrent4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ)
    (p : SpacetimePt4) (lam : Fin 4) : ℝ :=
  - ∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ ρ : Fin 4,
      observerHInv4 g4 τ p α α' * observerHInv4 g4 τ p β β' * observerU4 g4 τ p ρ *
        maxwellStress4 g4 p (riemannCov4 g4 p α β) (riemannCov4 g4 p α' β') lam ρ

/-- Pointwise dominant energy nonnegativity and `dτ`-coercivity for a single antisymmetric `2`-form
`F` via the Euclidean `L`-frame and 3-form sum-of-squares identity `2 |P|² ≤ |w^⊥|² |B|²`. -/
lemma maxwellStress4_dominant_energy {g4 : Sym2Field4} {U : Set SpacetimePt4}
    {τ : SpacetimePt4 → ℝ} (hlor : IsLorentzianMetric4 g4 U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {p : SpacetimePt4} (hp : p ∈ U)
    {F : Fin 4 → Fin 4 → ℝ} (hF_skew : ∀ μ ν : Fin 4, F μ ν = - F ν μ) :
    ((∀ w : Fin 4 → ℝ,
      (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * w α * w β ≤ 0) →
      (0 ≤ ∑ α : Fin 4, observerU4 g4 τ p α * w α) →
      0 ≤ - ∑ lam : Fin 4, ∑ ρ : Fin 4,
        w lam * observerU4 g4 τ p ρ * maxwellStress4 g4 p F F lam ρ) ∧
     ((timeGradNorm4 g4 τ p / 8) *
        (∑ μ : Fin 4, ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ ν' : Fin 4,
          observerHInv4 g4 τ p μ μ' * observerHInv4 g4 τ p ν ν' * F μ ν * F μ' ν') ≤
      - ∑ lam : Fin 4, ∑ ρ : Fin 4,
        pderivE4 lam τ p * observerU4 g4 τ p ρ * maxwellStress4 g4 p F F lam ρ)) := by
  obtain ⟨hκ_pos, hudτ, hgu, huu, _⟩ := observerU4_identities hlor htimelike hp
  have hH_pos := (observerH_posDef hlor htimelike hp).2
  obtain ⟨L, hH_LL, _⟩ := posDef_exists_mul_transpose_self4 hH_pos
  let Lm : Fin 4 → Fin 4 → ℝ := fun α a => L α a
  let Hm : Fin 4 → Fin 4 → ℝ := fun α β => observerHInv4 g4 τ p α β
  let ginv : Fin 4 → Fin 4 → ℝ := fun α β => (g4 p)⁻¹ α β
  have hginv_sym : ∀ a b : Fin 4, ginv a b = ginv b a :=
    fun a b => congrFun (congrFun (g4_mul_inv_of_lorentzian hlor hp).2.2.eq b) a
  have hHm_eq : ∀ α β : Fin 4, Hm α β = ∑ a : Fin 4, Lm α a * Lm β a := by
    intro α β
    have h := congrFun (congrFun hH_LL α) β
    simpa [Hm, Lm, Matrix.mul_apply, Matrix.transpose_apply] using h
  let u : Fin 4 → ℝ := observerU4 g4 τ p
  let u_cov : Fin 4 → ℝ := fun μ => ∑ α : Fin 4, g4 p μ α * u α
  have hu_cov_u : ∑ μ : Fin 4, u_cov μ * u μ = -1 := by
    dsimp [u_cov, u]
    have : (∑ μ : Fin 4, (∑ α : Fin 4, g4 p μ α * observerU4 g4 τ p α) * observerU4 g4 τ p μ) =
        ∑ α : Fin 4, ∑ β : Fin 4, g4 p α β * observerU4 g4 τ p α * observerU4 g4 τ p β := by
      simp only [Fin.sum_univ_four]; ring
    rw [this, huu]
  have hH_ucov : ∀ κ : Fin 4, ∑ μ : Fin 4, Hm μ κ * u_cov μ = - u κ := by
    intro κ
    have hId := (g4_mul_inv_of_lorentzian hlor hp).2.1
    have hg_ucov : ∑ μ : Fin 4, ginv μ κ * u_cov μ = u κ := by
      have h1 :
          (∑ μ : Fin 4, ginv μ κ * ∑ α : Fin 4, g4 p μ α * u α) =
          ∑ α : Fin 4, (∑ μ : Fin 4, ginv κ μ * g4 p μ α) * u α := by
        have hsym_k : ∀ μ : Fin 4, ginv μ κ = ginv κ μ := fun μ => hginv_sym μ κ
        simp_rw [hsym_k]
        simp only [Fin.sum_univ_four]; ring
      change (∑ μ : Fin 4, ginv μ κ * ∑ α : Fin 4, g4 p μ α * u α) = u κ
      rw [h1]
      have hd : ∀ α : Fin 4, (∑ μ : Fin 4, ginv κ μ * g4 p μ α) = if κ = α then 1 else 0 :=
        fun α => by simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId κ) α
      simp_rw [hd]; simp
    have h1 :
        (∑ μ : Fin 4, Hm μ κ * u_cov μ) =
        (∑ μ : Fin 4, ginv μ κ * u_cov μ) + 2 * u κ * (∑ μ : Fin 4, u_cov μ * u μ) := by
      dsimp [Hm, ginv, observerHInv4, u]
      simp only [Fin.sum_univ_four]; ring
    rw [h1, hg_ucov, hu_cov_u]; ring
  -- Keep `Ft` and `ut` opaque with `obtain` so `simp_rw` never loops!
  obtain ⟨Ft, hFt_def⟩ : ∃ Ft : Fin 4 → Fin 4 → ℝ,
      Ft = fun a b => ∑ μ : Fin 4, ∑ ν : Fin 4, Lm μ a * Lm ν b * F μ ν := ⟨_, rfl⟩
  obtain ⟨ut, hut_def⟩ : ∃ ut : Fin 4 → ℝ,
      ut = fun a => - ∑ μ : Fin 4, Lm μ a * u_cov μ := ⟨_, rfl⟩
  have hut_L : ∀ κ : Fin 4, u κ = ∑ a : Fin 4, Lm κ a * ut a := by
    intro κ
    have h1 : (∑ a : Fin 4, Lm κ a * ut a) =
        - ∑ μ : Fin 4, (∑ a : Fin 4, Lm μ a * Lm κ a) * u_cov μ := by
      rw [hut_def]; simp only [Fin.sum_univ_four]; ring
    rw [h1]; simp_rw [← hHm_eq]; rw [hH_ucov κ]; ring
  have hut_unit : ∑ a : Fin 4, (ut a) ^ 2 = 1 := by
    have h1 : (∑ a : Fin 4, (ut a) ^ 2) =
        - ∑ μ : Fin 4, u_cov μ * (∑ a : Fin 4, Lm μ a * ut a) := by
      have hut_pt : ∀ a : Fin 4, (ut a) ^ 2 = (- ∑ μ : Fin 4, Lm μ a * u_cov μ) * ut a := by
        intro a; rw [sq]; conv_lhs => arg 1; rw [congrFun hut_def a]
      simp_rw [hut_pt]
      simp only [Fin.sum_univ_four]; ring
    rw [h1]; simp_rw [← hut_L]; rw [hu_cov_u]; ring
  have hFt_skew : ∀ a b : Fin 4, Ft a b = - Ft b a := by
    intro a b
    rw [hFt_def]
    dsimp only
    conv_lhs => arg 2; ext μ; arg 2; ext ν; rw [hF_skew μ ν]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hFt_diag : ∀ a : Fin 4, Ft a a = 0 := fun a => by linarith [hFt_skew a a]
  obtain ⟨Et, hEt_def⟩ : ∃ Et : Fin 4 → ℝ,
      Et = fun b => ∑ a : Fin 4, ut a * Ft a b := ⟨_, rfl⟩
  obtain ⟨Bt, hBt_def⟩ : ∃ Bt : Fin 4 → Fin 4 → ℝ,
      Bt = fun a b => Ft a b - ut a * Et b + ut b * Et a := ⟨_, rfl⟩
  have hut_Et : ∑ b : Fin 4, ut b * Et b = 0 := by
    rw [hEt_def]
    simp only [Fin.sum_univ_four,
      hFt_diag 0, hFt_diag 1, hFt_diag 2, hFt_diag 3,
      hFt_skew 1 0, hFt_skew 2 0, hFt_skew 3 0, hFt_skew 2 1, hFt_skew 3 1, hFt_skew 3 2]
    ring
  have hBt_skew : ∀ a b : Fin 4, Bt a b = - Bt b a := by
    intro a b; rw [hBt_def]; dsimp only; linarith [hFt_skew a b]
  have hBt_diag : ∀ a : Fin 4, Bt a a = 0 := fun a => by linarith [hBt_skew a a]
  have hut_Bt : ∀ b : Fin 4, ∑ a : Fin 4, ut a * Bt a b = 0 := by
    intro b
    have h1 : (∑ a : Fin 4, ut a * Bt a b) =
        Et b - (∑ a : Fin 4, (ut a) ^ 2) * Et b + ut b * (∑ a : Fin 4, ut a * Et a) := by
      rw [hBt_def, hEt_def]; simp only [Fin.sum_univ_four]; ring
    rw [h1, hut_unit, hut_Et]; ring
  have hFt_norm_eq :
      (∑ μ : Fin 4, ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ ν' : Fin 4,
        observerHInv4 g4 τ p μ μ' * observerHInv4 g4 τ p ν ν' * F μ ν * F μ' ν') =
      ∑ a : Fin 4, ∑ b : Fin 4, (Ft a b) ^ 2 := by
    change (∑ μ : Fin 4, ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ ν' : Fin 4,
        Hm μ μ' * Hm ν ν' * F μ ν * F μ' ν') = _
    simp_rw [hHm_eq]
    rw [hFt_def]
    let P2 := Fin 4 × Fin 4
    have hL2 : ∀ f : P2 → ℝ, (∑ x : Fin 4, ∑ y : Fin 4, f (x, y)) = ∑ q : P2, f q :=
      fun _ => (Fintype.sum_prod_type _).symm
    trans (∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν *
      (∑ a : Fin 4, ∑ b : Fin 4, Lm μ a * Lm ν b *
        (∑ μ' : Fin 4, ∑ ν' : Fin 4, Lm μ' a * Lm ν' b * F μ' ν')))
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [Fin.sum_univ_four]; ring
    · let K22 : P2 → P2 → ℝ := fun mn ab =>
        Lm mn.1 ab.1 * Lm mn.2 ab.2 * F mn.1 mn.2 *
          (∑ μ' : Fin 4, ∑ ν' : Fin 4, Lm μ' ab.1 * Lm ν' ab.2 * F μ' ν')
      trans (∑ mn : P2, ∑ ab : P2, K22 mn ab)
      · rw [← hL2]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [← hL2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by dsimp [K22]; ring
      · rw [Finset.sum_comm, ← hL2]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← hL2]
        dsimp [K22]
        simp_rw [← Finset.sum_mul]
        exact (sq _).symm
  have hFt_EB :
      (∑ a : Fin 4, ∑ b : Fin 4, (Ft a b) ^ 2) =
      (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2) + 2 * (∑ b : Fin 4, (Et b) ^ 2) := by
    have hFt_eq : ∀ a b : Fin 4, Ft a b = Bt a b + ut a * Et b - ut b * Et a := by
      intro a b; rw [hBt_def]; dsimp only; ring
    simp_rw [hFt_eq]
    have hut_Bt2 : ∀ a : Fin 4, ∑ b : Fin 4, ut b * Bt a b = 0 := by
      intro a
      have : (∑ b : Fin 4, ut b * Bt a b) = - (∑ b : Fin 4, ut b * Bt b a) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [hBt_skew a b]; ring
      rw [this, hut_Bt a, neg_zero]
    have h1 :
        (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b + ut a * Et b - ut b * Et a) ^ 2) =
        (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2) +
        2 * (∑ a : Fin 4, (ut a) ^ 2) * (∑ b : Fin 4, (Et b) ^ 2) -
        2 * (∑ b : Fin 4, ut b * Et b) ^ 2 +
        2 * ∑ b : Fin 4, (∑ a : Fin 4, ut a * Bt a b) * Et b -
        2 * ∑ a : Fin 4, (∑ b : Fin 4, ut b * Bt a b) * Et a := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h1, hut_unit, hut_Et]
    simp_rw [hut_Bt, hut_Bt2, zero_mul, Finset.sum_const_zero]
    ring
  have hstress_eval : ∀ w : Fin 4 → ℝ,
      let wt : Fin 4 → ℝ := fun a => ∑ lam : Fin 4, Lm lam a * w lam
      let t_w : ℝ := ∑ a : Fin 4, ut a * wt a
      let wp : Fin 4 → ℝ := fun a => wt a - t_w * ut a
      (∑ α : Fin 4, u α * w α = t_w) ∧
      (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * w α * w β =
        (∑ a : Fin 4, (wp a) ^ 2) - t_w ^ 2) ∧
      (- ∑ lam : Fin 4, ∑ ρ : Fin 4, w lam * u ρ * maxwellStress4 g4 p F F lam ρ =
        t_w * ((1 / 2 : ℝ) * (∑ b : Fin 4, (Et b) ^ 2) +
               (1 / 4 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2)) -
        ∑ a : Fin 4, ∑ b : Fin 4, wp a * Bt a b * Et b) := by
    intro w
    dsimp only
    let wt : Fin 4 → ℝ := fun a => ∑ lam : Fin 4, Lm lam a * w lam
    let t_w : ℝ := ∑ a : Fin 4, ut a * wt a
    let wp : Fin 4 → ℝ := fun a => wt a - t_w * ut a
    have huw : ∑ α : Fin 4, u α * w α = t_w := by
      simp_rw [hut_L]
      dsimp [t_w, wt]
      simp only [Fin.sum_univ_four]; ring
    have hut_wp : ∑ a : Fin 4, ut a * wp a = 0 := by
      have h1 : (∑ a : Fin 4, ut a * wp a) = t_w - t_w * (∑ a : Fin 4, (ut a) ^ 2) := by
        dsimp [wp, t_w]; simp only [Fin.sum_univ_four]; ring
      rw [h1, hut_unit]; ring
    have hginv_L : ∀ α β : Fin 4, (g4 p)⁻¹ α β = (∑ a : Fin 4, Lm α a * Lm β a) - 2 * u α * u β := by
      intro α β
      rw [← hHm_eq α β]
      dsimp [Hm, observerHInv4, u]; ring
    have hww :
        ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * w α * w β =
          (∑ a : Fin 4, (wp a) ^ 2) - t_w ^ 2 := by
      simp_rw [hginv_L]
      have h1 :
          (∑ α : Fin 4, ∑ β : Fin 4, ((∑ a : Fin 4, Lm α a * Lm β a) - 2 * u α * u β) * w α * w β) =
          (∑ a : Fin 4, (wt a) ^ 2) - 2 * (∑ α : Fin 4, u α * w α) ^ 2 := by
        dsimp [wt]; simp only [Fin.sum_univ_four]; ring
      have h2 : (∑ a : Fin 4, (wp a) ^ 2) =
          (∑ a : Fin 4, (wt a) ^ 2) - 2 * t_w ^ 2 + t_w ^ 2 * (∑ a : Fin 4, (ut a) ^ 2) := by
        dsimp [wp, t_w]; simp only [Fin.sum_univ_four]; ring
      rw [h1, huw, h2, hut_unit]; ring
    refine ⟨huw, hww, ?_⟩
    have hF_diag0 : ∀ μ : Fin 4, F μ μ = 0 := fun μ => by linarith [hF_skew μ μ]
    have hskew_uu : ∑ ν : Fin 4, ∑ ρ : Fin 4, u ν * u ρ * F ρ ν = 0 := by
      simp only [Fin.sum_univ_four,
        hF_diag0 0, hF_diag0 1, hF_diag0 2, hF_diag0 3,
        hF_skew 1 0, hF_skew 2 0, hF_skew 3 0, hF_skew 2 1, hF_skew 3 1, hF_skew 3 2]
      ring
    have hEt_uF : ∀ b : Fin 4, Et b = ∑ ν : Fin 4, ∑ ρ : Fin 4, Lm ν b * u ρ * F ρ ν := by
      intro b
      rw [hEt_def, hFt_def]
      dsimp only
      simp_rw [hut_L]
      simp only [Fin.sum_univ_four]; ring
    have hL_Et : ∀ σ : Fin 4, ∑ b : Fin 4, Lm σ b * Et b =
        ∑ ν : Fin 4, (g4 p)⁻¹ σ ν * (∑ ρ : Fin 4, u ρ * F ρ ν) := by
      intro σ
      simp_rw [hginv_L]
      have h1 :
          (∑ ν : Fin 4, ((∑ b : Fin 4, Lm σ b * Lm ν b) - 2 * u σ * u ν) *
            (∑ ρ : Fin 4, u ρ * F ρ ν)) =
          (∑ b : Fin 4, Lm σ b * (∑ ν : Fin 4, ∑ ρ : Fin 4, Lm ν b * u ρ * F ρ ν)) -
          2 * u σ * (∑ ν : Fin 4, ∑ ρ : Fin 4, u ν * u ρ * F ρ ν) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1, hskew_uu]
      simp_rw [← hEt_uF]
      ring
    have hpart1 :
        (∑ lam : Fin 4, ∑ ρ : Fin 4, w lam * u ρ *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * F ρ σ + F μ ν * F ρ σ))) =
        2 * (- t_w * (∑ b : Fin 4, (Et b) ^ 2) + ∑ a : Fin 4, ∑ b : Fin 4, wp a * Bt a b * Et b) := by
      let E_raw : Fin 4 → ℝ := fun σ => ∑ ρ : Fin 4, u ρ * F ρ σ
      have hpull_rho : ∀ lam : Fin 4,
          (∑ ρ : Fin 4, w lam * u ρ *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              ginv lam μ * ginv ν σ * (F μ ν * F ρ σ + F μ ν * F ρ σ))) =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            ginv lam μ * w lam * F μ ν * (2 * ∑ σ : Fin 4, ginv ν σ * E_raw σ) := by
        intro lam
        dsimp [E_raw]
        trans (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            w lam * u ρ * F μ ν * ginv lam μ * (2 * ∑ σ : Fin 4, ginv ν σ * F ρ σ))
        · refine Finset.sum_congr rfl fun ρ _ => ?_
          simp only [Fin.sum_univ_four]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          simp only [Fin.sum_univ_four]; ring
      change (∑ lam : Fin 4, ∑ ρ : Fin 4, w lam * u ρ *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            ginv lam μ * ginv ν σ * (F μ ν * F ρ σ + F μ ν * F ρ σ))) = _
      simp_rw [hpull_rho]
      have hswap_lm :
          (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            ginv lam μ * w lam * F μ ν * (2 * ∑ σ : Fin 4, ginv ν σ * E_raw σ)) =
          2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
            (∑ lam : Fin 4, (g4 p)⁻¹ lam μ * w lam) * F μ ν *
            (∑ σ : Fin 4, (g4 p)⁻¹ ν σ * (∑ ρ : Fin 4, u ρ * F ρ σ)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        dsimp [ginv, E_raw]
        simp only [Fin.sum_univ_four]; ring
      rw [hswap_lm]
      simp_rw [← hL_Et]
      have hw_ginv : ∀ μ : Fin 4,
          (∑ lam : Fin 4, (g4 p)⁻¹ lam μ * w lam) =
          (∑ a : Fin 4, Lm μ a * (wt a - 2 * t_w * ut a)) := by
        intro μ
        simp_rw [hginv_L]
        have h1 : (∑ lam : Fin 4, ((∑ a : Fin 4, Lm lam a * Lm μ a) - 2 * u lam * u μ) * w lam) =
            (∑ a : Fin 4, Lm μ a * wt a) - 2 * (∑ lam : Fin 4, u lam * w lam) * u μ := by
          dsimp [wt]; simp only [Fin.sum_univ_four]; ring
        rw [h1, huw, hut_L μ]
        simp only [Fin.sum_univ_four]; ring
      simp_rw [hw_ginv]
      have h2 :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (∑ a : Fin 4, Lm μ a * (wt a - 2 * t_w * ut a)) * F μ ν *
            (∑ b : Fin 4, Lm ν b * Et b)) =
          ∑ a : Fin 4, ∑ b : Fin 4, (wt a - 2 * t_w * ut a) * Ft a b * Et b := by
        rw [hFt_def]
        trans (∑ μ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            (wt a - 2 * t_w * ut a) * Lm μ a * Et b * (∑ ν : Fin 4, Lm ν b * F μ ν))
        · refine Finset.sum_congr rfl fun μ _ => ?_
          simp only [Fin.sum_univ_four]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Fin.sum_univ_four]; ring
      rw [h2]
      have h3 :
          (∑ a : Fin 4, ∑ b : Fin 4, (wt a - 2 * t_w * ut a) * Ft a b * Et b) =
          (∑ a : Fin 4, ∑ b : Fin 4, wp a * Ft a b * Et b) -
          t_w * (∑ b : Fin 4, (∑ a : Fin 4, ut a * Ft a b) * Et b) := by
        dsimp [wp]; simp only [Fin.sum_univ_four]; ring
      have h4 :
          (∑ a : Fin 4, ∑ b : Fin 4, wp a * Ft a b * Et b) =
          (∑ a : Fin 4, ∑ b : Fin 4, wp a * Bt a b * Et b) +
          (∑ a : Fin 4, ut a * wp a) * (∑ b : Fin 4, (Et b) ^ 2) -
          (∑ b : Fin 4, ut b * Et b) * (∑ a : Fin 4, wp a * Et a) := by
        have hFt_eq : ∀ a b : Fin 4, Ft a b = Bt a b + ut a * Et b - ut b * Et a := by
          intro a b; rw [hBt_def]; dsimp only; ring
        simp_rw [hFt_eq]
        simp only [Fin.sum_univ_four]; ring
      rw [h3, h4, hut_wp, hut_Et]
      simp_rw [← congrFun hEt_def _]
      ring
    have hpart2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * F κ σ) =
        (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2) - 2 * (∑ b : Fin 4, (Et b) ^ 2) := by
      have hginv_H : ∀ α β : Fin 4, (g4 p)⁻¹ α β = Hm α β - 2 * u α * u β := by
        intro α β; dsimp [Hm, observerHInv4, u]; ring
      simp_rw [hginv_H]
      have hexp4 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (Hm μ κ - 2 * u μ * u κ) * (Hm ν σ - 2 * u ν * u σ) * F μ ν * F κ σ) =
          (∑ μ : Fin 4, ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            observerHInv4 g4 τ p μ κ * observerHInv4 g4 τ p ν σ * F μ ν * F κ σ) -
          2 * (∑ ν : Fin 4, ∑ σ : Fin 4,
            Hm ν σ * (∑ μ : Fin 4, u μ * F μ ν) * (∑ κ : Fin 4, u κ * F κ σ)) -
          2 * (∑ μ : Fin 4, ∑ κ : Fin 4,
            Hm μ κ * (∑ ν : Fin 4, u ν * F μ ν) * (∑ σ : Fin 4, u σ * F κ σ)) +
          4 * (∑ μ : Fin 4, ∑ ν : Fin 4, u μ * u ν * F μ ν) *
              (∑ κ : Fin 4, ∑ σ : Fin 4, u κ * u σ * F κ σ) := by
        dsimp only [Hm]
        trans (∑ μ : Fin 4, ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (observerHInv4 g4 τ p μ κ - 2 * u μ * u κ) *
              (observerHInv4 g4 τ p ν σ - 2 * u ν * u σ) * F μ ν * F κ σ)
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · trans (∑ μ : Fin 4, ∑ κ : Fin 4,
              (observerHInv4 g4 τ p μ κ - 2 * u μ * u κ) *
                ((∑ ν : Fin 4, ∑ σ : Fin 4, observerHInv4 g4 τ p ν σ * F μ ν * F κ σ) -
                 2 * (∑ ν : Fin 4, u ν * F μ ν) * (∑ σ : Fin 4, u σ * F κ σ)))
          · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun κ _ => ?_
            let H1 : Fin 4 → Fin 4 → ℝ := fun a b => observerHInv4 g4 τ p a b
            change (∑ ν : Fin 4, ∑ σ : Fin 4,
                (H1 μ κ - 2 * u μ * u κ) * (H1 ν σ - 2 * u ν * u σ) * F μ ν * F κ σ) =
              (H1 μ κ - 2 * u μ * u κ) *
                ((∑ ν : Fin 4, ∑ σ : Fin 4, H1 ν σ * F μ ν * F κ σ) -
                 2 * (∑ ν : Fin 4, u ν * F μ ν) * (∑ σ : Fin 4, u σ * F κ σ))
            simp only [Fin.sum_univ_four]; ring
          · let H1 : Fin 4 → Fin 4 → ℝ := fun a b => observerHInv4 g4 τ p a b
            let A1 : Fin 4 → Fin 4 → ℝ := fun μ κ => ∑ ν : Fin 4, ∑ σ : Fin 4, H1 ν σ * F μ ν * F κ σ
            let B1 : Fin 4 → ℝ := fun μ => ∑ ν : Fin 4, u ν * F μ ν
            have hA1 : (∑ μ : Fin 4, ∑ κ : Fin 4, H1 μ κ * A1 μ κ) =
                (∑ μ : Fin 4, ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, H1 μ κ * H1 ν σ * F μ ν * F κ σ) := by
              dsimp [A1]
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun κ _ => ?_
              simp only [Fin.sum_univ_four]; ring
            have hA2 : (∑ μ : Fin 4, ∑ κ : Fin 4, u μ * u κ * A1 μ κ) =
                ∑ ν : Fin 4, ∑ σ : Fin 4, H1 ν σ * (∑ μ : Fin 4, u μ * F μ ν) * (∑ κ : Fin 4, u κ * F κ σ) := by
              dsimp [A1]
              trans (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, H1 ν σ * (u μ * F μ ν) * (∑ κ : Fin 4, u κ * F κ σ))
              · refine Finset.sum_congr rfl fun μ _ => ?_
                simp only [Fin.sum_univ_four]; ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ν _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun σ _ => ?_
                simp only [Fin.sum_univ_four]; ring
            have hB_4 : (∑ μ : Fin 4, u μ * B1 μ) = ∑ μ : Fin 4, ∑ ν : Fin 4, u μ * u ν * F μ ν := by
              dsimp [B1]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
            have hsplit_mk :
                (∑ μ : Fin 4, ∑ κ : Fin 4, (H1 μ κ - 2 * u μ * u κ) * (A1 μ κ - 2 * B1 μ * B1 κ)) =
                (∑ μ : Fin 4, ∑ κ : Fin 4, H1 μ κ * A1 μ κ) -
                2 * (∑ μ : Fin 4, ∑ κ : Fin 4, u μ * u κ * A1 μ κ) -
                2 * (∑ μ : Fin 4, ∑ κ : Fin 4, H1 μ κ * B1 μ * B1 κ) +
                4 * (∑ μ : Fin 4, u μ * B1 μ) * (∑ κ : Fin 4, u κ * B1 κ) := by
              simp only [Fin.sum_univ_four]; ring
            have hlhs_eq :
                (∑ μ : Fin 4, ∑ κ : Fin 4,
                  (observerHInv4 g4 τ p μ κ - 2 * u μ * u κ) *
                    ((∑ ν : Fin 4, ∑ σ : Fin 4, observerHInv4 g4 τ p ν σ * F μ ν * F κ σ) -
                     2 * (∑ ν : Fin 4, u ν * F μ ν) * (∑ σ : Fin 4, u σ * F κ σ))) =
                (∑ μ : Fin 4, ∑ κ : Fin 4, (H1 μ κ - 2 * u μ * u κ) * (A1 μ κ - 2 * B1 μ * B1 κ)) := by
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun κ _ => ?_
              dsimp [H1, A1, B1]
            rw [hlhs_eq, hsplit_mk, hA1, hA2, hB_4]
      rw [hexp4, hFt_norm_eq, hFt_EB]
      have hH_E1 :
          (∑ ν : Fin 4, ∑ σ : Fin 4,
            Hm ν σ * (∑ μ : Fin 4, u μ * F μ ν) * (∑ κ : Fin 4, u κ * F κ σ)) =
          ∑ b : Fin 4, (Et b) ^ 2 := by
        let Er : Fin 4 → ℝ := fun ν => ∑ μ : Fin 4, u μ * F μ ν
        have hEt_Er : ∀ b : Fin 4, Et b = ∑ ν : Fin 4, Lm ν b * Er ν := by
          intro b; rw [hEt_uF b]; dsimp [Er]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ => by ring
        change (∑ ν : Fin 4, ∑ σ : Fin 4, Hm ν σ * Er ν * Er σ) = _
        simp_rw [hHm_eq, hEt_Er]
        simp only [Fin.sum_univ_four]; ring
      have hH_E2 :
          (∑ μ : Fin 4, ∑ κ : Fin 4,
            Hm μ κ * (∑ ν : Fin 4, u ν * F μ ν) * (∑ σ : Fin 4, u σ * F κ σ)) =
          ∑ b : Fin 4, (Et b) ^ 2 := by
        have hneg_F : ∀ c : Fin 4, (∑ ν : Fin 4, u ν * F c ν) = - (∑ ν : Fin 4, u ν * F ν c) := by
          intro c
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun ν _ => by rw [hF_skew c ν]; ring
        simp_rw [hneg_F]
        rw [← hH_E1]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun κ _ => by ring
      have hskew_uu2 : ∑ μ : Fin 4, ∑ ν : Fin 4, u μ * u ν * F μ ν = 0 := by
        rw [Finset.sum_comm, ← hskew_uu]
        exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by ring
      rw [hH_E1, hH_E2, hskew_uu2]
      ring
    unfold maxwellStress4
    have hsum_split :
        (- ∑ lam : Fin 4, ∑ ρ : Fin 4, w lam * u ρ *
          ((1 / 2 : ℝ) *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * F ρ σ + F μ ν * F ρ σ)) -
           (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * F κ σ))) =
        -(1 / 2 : ℝ) *
          (∑ lam : Fin 4, ∑ ρ : Fin 4, w lam * u ρ *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * F ρ σ + F μ ν * F ρ σ))) +
        (1 / 4 : ℝ) * (∑ lam : Fin 4, u lam * w lam) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * F κ σ) := by
      let S3 : Fin 4 → Fin 4 → ℝ := fun lam ρ =>
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * F ρ σ + F μ ν * F ρ σ)
      let S4 : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * F κ σ
      change (- ∑ lam : Fin 4, ∑ ρ : Fin 4, w lam * u ρ *
        ((1 / 2 : ℝ) * S3 lam ρ - (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) * S4)) =
        -(1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ ρ : Fin 4, w lam * u ρ * S3 lam ρ) +
        (1 / 4 : ℝ) * (∑ lam : Fin 4, u lam * w lam) * S4
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [hsum_split, hpart1, hpart2, huw]
    ring
  have hgrassmann : ∀ wp : Fin 4 → ℝ,
      2 * (∑ b : Fin 4, (∑ a : Fin 4, wp a * Bt a b) ^ 2) ≤
        (∑ a : Fin 4, (wp a) ^ 2) * (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2) := by
    intro wp
    have hid :
        (∑ a : Fin 4, (wp a) ^ 2) * (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2) -
          2 * (∑ b : Fin 4, (∑ a : Fin 4, wp a * Bt a b) ^ 2) =
        (1 / 3 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (Bt a b * wp c + Bt b c * wp a + Bt c a * wp b) ^ 2 := by
      simp only [Fin.sum_univ_four,
        hBt_diag 0, hBt_diag 1, hBt_diag 2, hBt_diag 3,
        hBt_skew 1 0, hBt_skew 2 0, hBt_skew 3 0, hBt_skew 2 1, hBt_skew 3 1, hBt_skew 3 2]
      ring
    have hnn : 0 ≤ (1 / 3 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (Bt a b * wp c + Bt b c * wp a + Bt c a * wp b) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  constructor
  · intro w hw_caus hw_fut
    obtain ⟨huw, hww, heval⟩ := hstress_eval w
    let wt : Fin 4 → ℝ := fun a => ∑ lam : Fin 4, Lm lam a * w lam
    let t_w : ℝ := ∑ a : Fin 4, ut a * wt a
    let wp : Fin 4 → ℝ := fun a => wt a - t_w * ut a
    rw [heval]
    have htw_nn : 0 ≤ t_w := by dsimp only [t_w, wt]; rwa [← huw]
    have hwp_le_tw : ∑ a : Fin 4, (wp a) ^ 2 ≤ t_w ^ 2 := by
      change (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * w α * w β) =
        (∑ a : Fin 4, (wp a) ^ 2) - t_w ^ 2 at hww
      linarith
    let Pt : Fin 4 → ℝ := fun b => ∑ a : Fin 4, wp a * Bt a b
    have hPE : ∑ a : Fin 4, ∑ b : Fin 4, wp a * Bt a b * Et b = ∑ b : Fin 4, Pt b * Et b := by
      dsimp [Pt]; simp only [Fin.sum_univ_four]; ring
    change 0 ≤ t_w * _ - (∑ a : Fin 4, ∑ b : Fin 4, wp a * Bt a b * Et b)
    rw [hPE]
    have hPt_bd : 2 * (∑ b : Fin 4, (Pt b) ^ 2) ≤ t_w ^ 2 * (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2) :=
      le_trans (hgrassmann wp)
        (mul_le_mul_of_nonneg_right hwp_le_tw
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rcases eq_or_lt_of_le htw_nn with htw0 | htw_pos
    · have hPt0 : ∑ b : Fin 4, (Pt b) ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ b : Fin 4, (Pt b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← htw0] at hPt_bd
        linarith
      have hPt_each : ∀ b : Fin 4, Pt b = 0 := by
        intro b
        have hle := Finset.single_le_sum (f := fun c : Fin 4 => (Pt c) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        rw [hPt0] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      rw [← htw0]
      simp [hPt_each]
    · have htw_ne : t_w ≠ 0 := ne_of_gt htw_pos
      have hsq_id :
          t_w * ((1 / 2 : ℝ) * (∑ b : Fin 4, (Et b) ^ 2) +
                 (1 / 4 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2)) -
            (∑ b : Fin 4, Pt b * Et b) =
          (1 / (2 * t_w)) * (∑ b : Fin 4, (t_w * Et b - Pt b) ^ 2) +
          (1 / (4 * t_w)) * (t_w ^ 2 * (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2) -
            2 * (∑ b : Fin 4, (Pt b) ^ 2)) := by
        field_simp [htw_ne]
        simp only [Fin.sum_univ_four]
        ring
      rw [hsq_id]
      have h1 : 0 ≤ (1 / (2 * t_w)) * (∑ b : Fin 4, (t_w * Et b - Pt b) ^ 2) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 : 0 ≤ (1 / (4 * t_w)) * (t_w ^ 2 * (∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2) -
          2 * (∑ b : Fin 4, (Pt b) ^ 2)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
  · obtain ⟨huw, hww, heval⟩ := hstress_eval (fun lam => pderivE4 lam τ p)
    rw [heval, hFt_norm_eq, hFt_EB]
    let wt : Fin 4 → ℝ := fun a => ∑ lam : Fin 4, Lm lam a * pderivE4 lam τ p
    let t_w : ℝ := ∑ a : Fin 4, ut a * wt a
    let wp : Fin 4 → ℝ := fun a => wt a - t_w * ut a
    have htw_eq : t_w = timeGradNorm4 g4 τ p := by dsimp only [t_w, wt]; rw [← huw]; exact hudτ
    have hww_dτ :
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p) =
        - (timeGradNorm4 g4 τ p) ^ 2 := by
      have hS_pos : 0 < - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p :=
        neg_pos.mpr (htimelike p hp)
      have hsq := Real.sq_sqrt (le_of_lt hS_pos)
      change (timeGradNorm4 g4 τ p) ^ 2 = _ at hsq
      linarith
    have hwp_sq0 : ∑ a : Fin 4, (wp a) ^ 2 = 0 := by
      change (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p) =
        (∑ a : Fin 4, (wp a) ^ 2) - t_w ^ 2 at hww
      rw [hww_dτ, htw_eq] at hww
      linarith
    have hwp_each : ∀ a : Fin 4, wp a = 0 := by
      intro a
      have hle := Finset.single_le_sum (f := fun c : Fin 4 => (wp c) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      rw [hwp_sq0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hPE0 : ∑ a : Fin 4, ∑ b : Fin 4, wp a * Bt a b * Et b = 0 := by
      simp [hwp_each]
    change _ ≤ t_w * _ - (∑ a : Fin 4, ∑ b : Fin 4, wp a * Bt a b * Et b)
    rw [hPE0, sub_zero, htw_eq]
    have hE_nn : 0 ≤ ∑ b : Fin 4, (Et b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB_nn : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, (Bt a b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hκ_pos]

/-- Bilinearity of `maxwellStress4` in its two `2`-form slots:
`maxwellStress4 (∑_i c_i F_i) (∑_j d_j G_j) = ∑_{i,j} c_i d_j maxwellStress4 F_i G_j`. -/
lemma maxwellStress4_sum_left {ι : Type*} (s : Finset ι) (g4 : Sym2Field4) (p : SpacetimePt4)
    (c : ι → ℝ) (F : ι → Fin 4 → Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℝ) (lam ρ : Fin 4) :
    maxwellStress4 g4 p (fun μ ν => ∑ i ∈ s, c i * F i μ ν) G lam ρ =
      ∑ i ∈ s, c i * maxwellStress4 g4 p (F i) G lam ρ := by
  induction s using Finset.cons_induction_on with
  | empty =>
      unfold maxwellStress4
      simp
  | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      have hadd : ∀ (F1 F2 : Fin 4 → Fin 4 → ℝ) (r : ℝ),
          maxwellStress4 g4 p (fun μ ν => r * F1 μ ν + F2 μ ν) G lam ρ =
            r * maxwellStress4 g4 p F1 G lam ρ + maxwellStress4 g4 p F2 G lam ρ := by
        intro F1 F2 r
        unfold maxwellStress4
        have h1 :
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                ((r * F1 μ ν + F2 μ ν) * G ρ σ + G μ ν * (r * F1 ρ σ + F2 ρ σ))) =
            r * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F1 μ ν * G ρ σ + G μ ν * F1 ρ σ)) +
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F2 μ ν * G ρ σ + G μ ν * F2 ρ σ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ => by ring
        have h2 :
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (r * F1 μ ν + F2 μ ν) * G κ σ) =
            r * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F1 μ ν * G κ σ) +
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F2 μ ν * G κ σ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ => by ring
        rw [h1, h2]; ring
      rw [hadd (F a) (fun μ ν => ∑ i ∈ s, c i * F i μ ν) (c a), ih]

lemma maxwellStress4_symm {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (F G : Fin 4 → Fin 4 → ℝ) (lam ρ : Fin 4) :
    maxwellStress4 g4 p F G lam ρ = maxwellStress4 g4 p G F lam ρ := by
  have hginv_sym : ∀ a b : Fin 4, (g4 p)⁻¹ a b = (g4 p)⁻¹ b a :=
    fun a b => congrFun (congrFun (g4_mul_inv_of_lorentzian hlor hp).2.2.eq b) a
  unfold maxwellStress4
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun σ _ => by ring
  · congr 1
    let P2 := Fin 4 × Fin 4
    have hL2 : ∀ f : P2 → ℝ, (∑ x : Fin 4, ∑ y : Fin 4, f (x, y)) = ∑ q : P2, f q :=
      fun _ => (Fintype.sum_prod_type _).symm
    let K : P2 → P2 → ℝ := fun mn ks =>
      (g4 p)⁻¹ mn.1 ks.1 * (g4 p)⁻¹ mn.2 ks.2 * F mn.1 mn.2 * G ks.1 ks.2
    trans (∑ mn : P2, ∑ ks : P2, K mn ks)
    · rw [← hL2]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => hL2 (K (μ, ν))
    · rw [Finset.sum_comm, ← hL2]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [← hL2]
      refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => ?_
      dsimp [K]
      rw [hginv_sym κ μ, hginv_sym σ ν]; ring

/-- Future-causal nonnegativity and `dτ`-coercivity of the Bel–Robinson current `belRobinsonCurrent4`. -/
lemma belRobinsonCurrent4_positivity_and_coercivity {g4 : Sym2Field4} {U : Set SpacetimePt4}
    {τ : SpacetimePt4 → ℝ} (hlor : IsLorentzianMetric4 g4 U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {p : SpacetimePt4} (hp : p ∈ U) :
    (∀ w : Fin 4 → ℝ,
      (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * w α * w β ≤ 0) →
      (0 ≤ ∑ α : Fin 4, observerU4 g4 τ p α * w α) →
      0 ≤ ∑ lam : Fin 4, belRobinsonCurrent4 g4 τ p lam * w lam) ∧
    (∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      observerHInv4 g4 τ p = L * Lᵀ ∧
      IsUnit L.det ∧
      (timeGradNorm4 g4 τ p / 8) *
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            L α a * L β b * L μ c * L ν d * riemannCov4 g4 p α β μ ν) ^ 2) ≤
      ∑ lam : Fin 4, belRobinsonCurrent4 g4 τ p lam * pderivE4 lam τ p) := by
  have hH_pos := (observerH_posDef hlor htimelike hp).2
  obtain ⟨L, hH_LL, hL_unit⟩ := posDef_exists_mul_transpose_self4 hH_pos
  let Lm : Fin 4 → Fin 4 → ℝ := fun α a => L α a
  have hHm_eq : ∀ α β : Fin 4, observerHInv4 g4 τ p α β = ∑ a : Fin 4, Lm α a * Lm β a := by
    intro α β
    have h := congrFun (congrFun hH_LL α) β
    simpa [Lm, Matrix.mul_apply, Matrix.transpose_apply] using h
  let P2 := Fin 4 × Fin 4
  have hL2 : ∀ f : P2 → ℝ, (∑ x : Fin 4, ∑ y : Fin 4, f (x, y)) = ∑ q : P2, f q :=
    fun _ => (Fintype.sum_prod_type _).symm
  let Fab : P2 → Fin 4 → Fin 4 → ℝ := fun ab μ ν =>
    ∑ q : P2, (Lm q.1 ab.1 * Lm q.2 ab.2) * riemannCov4 g4 p q.1 q.2 μ ν
  have hFab_skew : ∀ (ab : P2) (μ ν : Fin 4), Fab ab μ ν = - Fab ab ν μ := by
    intro ab μ ν
    dsimp [Fab]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [riemannCov4_skew_right g4 p q.1 q.2 μ ν]; ring
  -- Express `belRobinsonCurrent4 g4 τ p lam` cleanly via `maxwellStress4_sum_left` & `maxwellStress4_symm`
  have hJ_ab : ∀ lam : Fin 4,
      belRobinsonCurrent4 g4 τ p lam =
        - ∑ ab : P2, ∑ ρ : Fin 4,
            observerU4 g4 τ p ρ * maxwellStress4 g4 p (Fab ab) (Fab ab) lam ρ := by
    intro lam
    have h1 : ∀ ρ : Fin 4,
        (∑ ab : P2, maxwellStress4 g4 p (Fab ab) (Fab ab) lam ρ) =
        ∑ q : P2, ∑ q' : P2,
          (∑ a : Fin 4, Lm q.1 a * Lm q'.1 a) * (∑ b : Fin 4, Lm q.2 b * Lm q'.2 b) *
            maxwellStress4 g4 p (riemannCov4 g4 p q.1 q.2) (riemannCov4 g4 p q'.1 q'.2) lam ρ := by
      intro ρ
      have hbil : ∀ ab : P2,
          maxwellStress4 g4 p (Fab ab) (Fab ab) lam ρ =
            ∑ q : P2, ∑ q' : P2,
              (Lm q.1 ab.1 * Lm q.2 ab.2) * (Lm q'.1 ab.1 * Lm q'.2 ab.2) *
                maxwellStress4 g4 p (riemannCov4 g4 p q.1 q.2) (riemannCov4 g4 p q'.1 q'.2) lam ρ := by
        intro ab
        dsimp only [Fab]
        rw [maxwellStress4_sum_left Finset.univ g4 p]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [maxwellStress4_symm hlor hp (riemannCov4 g4 p q.1 q.2),
          maxwellStress4_sum_left Finset.univ g4 p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [maxwellStress4_symm hlor hp (riemannCov4 g4 p q'.1 q'.2)]
        ring
      simp_rw [hbil]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [← Finset.sum_mul, ← hL2]
      congr 1
      simp only [Fin.sum_univ_four]; ring
    have h2 :
        (∑ ab : P2, ∑ ρ : Fin 4,
          observerU4 g4 τ p ρ * maxwellStress4 g4 p (Fab ab) (Fab ab) lam ρ) =
        ∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ ρ : Fin 4,
          observerHInv4 g4 τ p α α' * observerHInv4 g4 τ p β β' * observerU4 g4 τ p ρ *
            maxwellStress4 g4 p (riemannCov4 g4 p α β) (riemannCov4 g4 p α' β') lam ρ := by
      rw [Finset.sum_comm]
      trans (∑ ρ : Fin 4, observerU4 g4 τ p ρ *
          (∑ ab : P2, maxwellStress4 g4 p (Fab ab) (Fab ab) lam ρ))
      · exact Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum _ _ _).symm
      · simp_rw [h1, hHm_eq]
        trans (∑ q : P2, ∑ q' : P2, ∑ ρ : Fin 4,
            (∑ a : Fin 4, Lm q.1 a * Lm q'.1 a) * (∑ b : Fin 4, Lm q.2 b * Lm q'.2 b) *
              observerU4 g4 τ p ρ *
              maxwellStress4 g4 p (riemannCov4 g4 p q.1 q.2) (riemannCov4 g4 p q'.1 q'.2) lam ρ)
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun ρ _ => by ring
        · rw [← hL2]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          simp_rw [← hL2]
          exact Finset.sum_congr rfl fun α' _ => Finset.sum_comm
    unfold belRobinsonCurrent4
    rw [← h2]
  have hJ_w : ∀ w : Fin 4 → ℝ,
      ∑ lam : Fin 4, belRobinsonCurrent4 g4 τ p lam * w lam =
        ∑ ab : P2,
          (- ∑ lam : Fin 4, ∑ ρ : Fin 4,
            w lam * observerU4 g4 τ p ρ * maxwellStress4 g4 p (Fab ab) (Fab ab) lam ρ) := by
    intro w
    simp_rw [hJ_ab, neg_mul, Finset.sum_mul]
    rw [Finset.sum_neg_distrib, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ab _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    exact Finset.sum_congr rfl fun ρ _ => by ring
  constructor
  · intro w hw_caus hw_fut
    rw [hJ_w w]
    refine Finset.sum_nonneg fun ab _ => ?_
    exact (maxwellStress4_dominant_energy hlor htimelike hp (hFab_skew ab)).1 w hw_caus hw_fut
  · refine ⟨L, hH_LL, hL_unit, ?_⟩
    rw [hJ_w (fun lam => pderivE4 lam τ p), ← hL2]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hcoerc := (maxwellStress4_dominant_energy hlor htimelike hp (hFab_skew (a, b))).2
    have hnorm_cd :
        (∑ μ : Fin 4, ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ ν' : Fin 4,
          observerHInv4 g4 τ p μ μ' * observerHInv4 g4 τ p ν ν' *
            Fab (a, b) μ ν * Fab (a, b) μ' ν') =
        ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            L α a * L β b * L μ c * L ν d * riemannCov4 g4 p α β μ ν) ^ 2 := by
      simp_rw [hHm_eq]
      let X : Fin 4 → Fin 4 → ℝ := Fab (a, b)
      have hX_eq : ∀ μ ν : Fin 4,
          X μ ν = ∑ α : Fin 4, ∑ β : Fin 4, L α a * L β b * riemannCov4 g4 p α β μ ν := by
        intro μ ν; dsimp [X, Fab, Lm]; rw [← hL2]
      have hinner_cd : ∀ c d : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            L α a * L β b * L μ c * L ν d * riemannCov4 g4 p α β μ ν) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, Lm μ c * Lm ν d * X μ ν := by
        intro c d
        simp_rw [hX_eq]
        let Q : P2 → P2 → ℝ := fun ab' mn =>
          L ab'.1 a * L ab'.2 b * L mn.1 c * L mn.2 d * riemannCov4 g4 p ab'.1 ab'.2 mn.1 mn.2
        trans (∑ q : P2, ∑ r : P2, Q q r)
        · simp_rw [← hL2]; rfl
        · rw [Finset.sum_comm, ← hL2]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          rw [← hL2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => by dsimp [Q, Lm]; ring
      simp_rw [hinner_cd]
      change (∑ μ : Fin 4, ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ ν' : Fin 4,
          (∑ c : Fin 4, Lm μ c * Lm μ' c) * (∑ d : Fin 4, Lm ν d * Lm ν' d) * X μ ν * X μ' ν') =
        ∑ c : Fin 4, ∑ d : Fin 4, (∑ μ : Fin 4, ∑ ν : Fin 4, Lm μ c * Lm ν d * X μ ν) ^ 2
      trans (∑ μ : Fin 4, ∑ ν : Fin 4, X μ ν *
        (∑ c : Fin 4, ∑ d : Fin 4, Lm μ c * Lm ν d *
          (∑ μ' : Fin 4, ∑ ν' : Fin 4, Lm μ' c * Lm ν' d * X μ' ν')))
      · refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        simp only [Fin.sum_univ_four]; ring
      · let Rk : P2 → P2 → ℝ := fun mn cd =>
          Lm mn.1 cd.1 * Lm mn.2 cd.2 * X mn.1 mn.2 *
            (∑ μ' : Fin 4, ∑ ν' : Fin 4, Lm μ' cd.1 * Lm ν' cd.2 * X μ' ν')
        trans (∑ mn : P2, ∑ cd : P2, Rk mn cd)
        · rw [← hL2]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          rw [← hL2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by dsimp [Rk]; ring
        · rw [Finset.sum_comm, ← hL2]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          rw [← hL2]
          dsimp [Rk]
          simp_rw [← Finset.sum_mul]
          exact (sq _).symm
    rwa [← hnorm_cd]

/-! #### Section 2.1B: Principal divergence cancellation, 4D Lebesgue IBP, and Carleman cap -/

lemma contDiff_pderivE4 {n : ℕ} {f : SpacetimePt4 → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (lam : Fin 4) :
    ContDiff ℝ n (pderivE4 lam f) := by
  have hfd : ContDiff ℝ n (fderiv ℝ f) :=
    hf.fderiv_right (m := n) (by exact_mod_cast le_rfl)
  exact ((ContinuousLinearMap.apply ℝ ℝ (basisE4 lam)).contDiff.of_le le_top).comp hfd

private lemma contDiff_normSq4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : SpacetimePt4 => ‖p‖ ^ 2) := by
  have heq : (fun p : SpacetimePt4 => ‖p‖ ^ 2) =
      fun p : SpacetimePt4 => ∑ μ : Fin 4, (p μ) ^ 2 := by
    ext p
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun μ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun μ _ => ((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.pow 2)

private lemma integral_cutoff_pderivE4 (lam : Fin 4) {χ V : SpacetimePt4 → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_cpt : HasCompactSupport χ) (hV : ContDiff ℝ 1 V) :
    (∫ p : SpacetimePt4, χ p * pderivE4 lam V p) =
      - ∫ p : SpacetimePt4, pderivE4 lam χ p * V p := by
  have hdχ_cont : Continuous (pderivE4 lam χ) := (contDiff_pderivE4 hχ lam).continuous
  have hdV_cont : Continuous (pderivE4 lam V) := (contDiff_pderivE4 hV lam).continuous
  have hdχ_cpt : HasCompactSupport (pderivE4 lam χ) := by
    refine HasCompactSupport.intro hχ_cpt.isCompact fun p hp => ?_
    have hzero_nhds : χ =ᶠ[nhds p] 0 := by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(tsupport χ)ᶜ, fun q hq => image_eq_zero_of_notMem_tsupport hq,
        isOpen_compl_iff.mpr hχ_cpt.isCompact.isClosed, hp⟩
    simp [pderivE4, hzero_nhds.fderiv_eq]
  have hcpt1 : HasCompactSupport (fun p => pderivE4 lam χ p * V p) :=
    HasCompactSupport.intro hdχ_cpt.isCompact fun p hp => by
      simp [image_eq_zero_of_notMem_tsupport hp]
  have hcpt2 : HasCompactSupport (fun p => χ p * pderivE4 lam V p) :=
    HasCompactSupport.intro hχ_cpt.isCompact fun p hp => by
      simp [image_eq_zero_of_notMem_tsupport hp]
  have hcpt3 : HasCompactSupport (fun p => χ p * V p) :=
    HasCompactSupport.intro hχ_cpt.isCompact fun p hp => by
      simp [image_eq_zero_of_notMem_tsupport hp]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdχ_cont.mul hV.continuous).integrable_of_hasCompactSupport hcpt1)
    ((hχ.continuous.mul hdV_cont).integrable_of_hasCompactSupport hcpt2)
    ((hχ.continuous.mul hV.continuous).integrable_of_hasCompactSupport hcpt3)
    (fun p _ => hχ.differentiable one_ne_zero p)
    (fun p _ => hV.differentiable one_ne_zero p)

/-- Compactly supported `C¹` functions on `ℝ^{1+3}` integrate to zero under any partial derivative
`pderivE4 lam`. -/
lemma integral_pderivE4_eq_zero_of_hasCompactSupport (lam : Fin 4) {V : SpacetimePt4 → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_cpt : HasCompactSupport V) :
    (∫ p : SpacetimePt4, pderivE4 lam V p) = 0 := by
  obtain ⟨R, hR_sub⟩ := hV_cpt.isCompact.isBounded.subset_ball (0 : SpacetimePt4)
  let M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let χ : SpacetimePt4 → ℝ := fun p => Real.smoothTransition ((4 - ‖(1 / M) • p‖ ^ 2) / 3)
  have hχ_cd : ContDiff ℝ 1 χ := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : SpacetimePt4 => ‖(1 / M) • p‖ ^ 2) :=
      contDiff_normSq4.comp (contDiff_id.const_smul (1 / M))
    have h2 : ContDiff ℝ (⊤ : ℕ∞) χ :=
      (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
        ((contDiff_const.sub h1).div_const 3)
    exact h2.of_le (by simp)
  have hχ_cpt : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : SpacetimePt4) (2 * M)) fun p hp => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hp
    apply Real.smoothTransition.zero_of_nonpos
    have hnorm : 2 < ‖(1 / M) • p‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M), one_div_mul_eq_div]
      exact (lt_div_iff₀ hM_pos).mpr hp
    have hsq : 4 ≤ ‖(1 / M) • p‖ ^ 2 := by nlinarith [norm_nonneg ((1 / M) • p)]
    linarith
  have hχ_one : ∀ p ∈ Metric.ball (0 : SpacetimePt4) M, χ p = 1 := fun p hp => by
    simp only [Metric.mem_ball, dist_zero_right] at hp
    apply Real.smoothTransition.one_of_one_le
    have hnorm : ‖(1 / M) • p‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M), one_div_mul_eq_div]
      exact (div_le_one hM_pos).mpr (le_of_lt hp)
    have hsq : ‖(1 / M) • p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 / M) • p)]
    linarith
  have hsub_ball : tsupport V ⊆ Metric.ball (0 : SpacetimePt4) M := fun p hp => by
    have hpR : ‖p‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR_sub hp
    have hRM : R < M := by dsimp [M]; linarith [le_max_left R 1]
    simpa [Metric.mem_ball, dist_zero_right] using lt_trans hpR hRM
  have hlhs : (∫ p : SpacetimePt4, χ p * pderivE4 lam V p) = ∫ p : SpacetimePt4, pderivE4 lam V p := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Metric.ball (0 : SpacetimePt4) M
    · simp [hχ_one p hp]
    · have hnot : p ∉ tsupport V := fun h => hp (hsub_ball h)
      have hzero_nhds : V =ᶠ[nhds p] 0 := by
        rw [Filter.EventuallyEq, eventually_nhds_iff]
        exact ⟨(tsupport V)ᶜ, fun q hq => image_eq_zero_of_notMem_tsupport hq,
          isOpen_compl_iff.mpr hV_cpt.isCompact.isClosed, hnot⟩
      simp [pderivE4, hzero_nhds.fderiv_eq]
  have hrhs : (∫ p : SpacetimePt4, pderivE4 lam χ p * V p) = 0 := by
    have hzero : ∀ p : SpacetimePt4, pderivE4 lam χ p * V p = 0 := fun p => by
      by_cases hp : p ∈ tsupport V
      · have hball : Metric.ball (0 : SpacetimePt4) M ∈ nhds p :=
          Metric.isOpen_ball.mem_nhds (hsub_ball hp)
        have hone_nhds : χ =ᶠ[nhds p] (fun _ => (1 : ℝ)) := by
          filter_upwards [hball] with q hq using hχ_one q hq
        have hd0 : pderivE4 lam χ p = 0 := by
          simp [pderivE4, hone_nhds.fderiv_eq]
        simp [hd0]
      · simp [image_eq_zero_of_notMem_tsupport hp]
    simp [hzero]
  linarith [integral_cutoff_pderivE4 lam hχ_cd hχ_cpt hV]

private lemma exists_deriv_smoothTransition_bound :
    ∃ B_st : ℝ, 1 ≤ B_st ∧ ∀ u : ℝ,
      0 ≤ deriv Real.smoothTransition u ∧ deriv Real.smoothTransition u ≤ B_st := by
  have hc2 : ContDiff ℝ (2 : ℕ∞ω) Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 2)).of_le le_rfl
  have hc1 : ContDiff ℝ (1 : ℕ∞ω) (deriv Real.smoothTransition) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl] at hc2
    exact (contDiff_succ_iff_deriv.mp hc2).2.2
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hc1.continuous.continuousOn
  refine ⟨max 1 B1, le_max_left _ _, fun u => ⟨Real.smoothTransition.monotone.deriv_nonneg, ?_⟩⟩
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · have h1 : |deriv Real.smoothTransition u| ≤ B1 := by
      simpa [Real.norm_eq_abs] using hB1 u hu
    exact le_trans (le_abs_self _) (le_trans h1 (le_max_right _ _))
  · simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hd0 : deriv Real.smoothTransition u = 0 := by
      rcases hu with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[nhds u] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hlt] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[nhds u] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
    rw [hd0]
    exact le_trans zero_le_one (le_max_left _ _)

private def maxZeroPow4 (t : ℝ) : ℝ := (max (0 : ℝ) t) ^ 4

private lemma hasDerivAt_maxZeroPow4 (t : ℝ) :
    HasDerivAt maxZeroPow4 (4 * (max (0 : ℝ) t) ^ 3) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : maxZeroPow4 =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hlt] with y hy
      simp [maxZeroPow4, max_eq_left (le_of_lt hy)]
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv
      (by rw [max_eq_left (le_of_lt hlt)]; ring)
  · rw [max_self]
    have h0 : (4 * (0 : ℝ) ^ 3) = 0 := by ring
    rw [h0, hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · have hev_l : slope maxZeroPow4 0 =ᶠ[𝓝[<] (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
        simp [slope, maxZeroPow4, max_eq_left (le_of_lt hy)]
      exact tendsto_const_nhds.congr' hev_l.symm
    · have hev_r : slope maxZeroPow4 0 =ᶠ[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ 3 := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        have hne : y ≠ 0 := ne_of_gt hy
        dsimp [slope, maxZeroPow4]
        rw [max_eq_right (le_of_lt hy), max_self]
        field_simp [hne]
        ring
      have ht_pow : Tendsto (fun y : ℝ => y ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using ((continuous_pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact ht_pow.congr' hev_r.symm
  · have hev : maxZeroPow4 =ᶠ[nhds t] fun y : ℝ => y ^ 4 := by
      filter_upwards [(isOpen_lt' (0 : ℝ)).mem_nhds hgt] with y hy
      simp [maxZeroPow4, max_eq_right (le_of_lt hy)]
    exact ((hasDerivAt_pow 4 t).congr_of_eventuallyEq hev).congr_deriv
      (by rw [max_eq_right (le_of_lt hgt)]; norm_num)

private lemma contDiff_one_maxZeroPow4 : ContDiff ℝ 1 maxZeroPow4 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_maxZeroPow4 t).differentiableAt, ?_⟩
  have hdeq : deriv maxZeroPow4 = fun t : ℝ => 4 * (max (0 : ℝ) t) ^ 3 :=
    funext fun t => (hasDerivAt_maxZeroPow4 t).deriv
  rw [hdeq]
  exact continuous_const.mul ((continuous_const.max continuous_id).pow 3)

private lemma pderivE4_comp_1d {φ : ℝ → ℝ} {f : SpacetimePt4 → ℝ} {p : SpacetimePt4} {φ' : ℝ}
    (hφ : HasDerivAt φ φ' (f p)) (hf : DifferentiableAt ℝ f p) (lam : Fin 4) :
    pderivE4 lam (fun q => φ (f q)) p = φ' * pderivE4 lam f p := by
  unfold pderivE4
  have hc : HasFDerivAt (φ ∘ f) (φ' • fderiv ℝ f p) p :=
    hφ.comp_hasFDerivAt p hf.hasFDerivAt
  change fderiv ℝ (φ ∘ f) p (basisE4 lam) = _
  rw [hc.fderiv]
  simp [smul_eq_mul]

private lemma contDiff_one_zero_ext_ball4 {U : Set SpacetimePt4} (hU : IsOpen U)
    {p_c : SpacetimePt4} {r_ball : ℝ} (hr : 0 < r_ball)
    (hball_sub : Metric.closedBall p_c (2 * r_ball) ⊆ U)
    {ψ F : SpacetimePt4 → ℝ}
    (hψ : ContDiff ℝ 1 ψ)
    (hψ_zero : ∀ q : SpacetimePt4, (7 / 4 : ℝ) * r_ball ≤ ‖q - p_c‖ → ψ q = 0)
    (hF : ContDiffOn ℝ 1 F U) :
    let V : SpacetimePt4 → ℝ :=
      (Metric.ball p_c (2 * r_ball)).indicator (fun q => ψ q * F q)
    ContDiff ℝ 1 V ∧ HasCompactSupport V ∧
      ∀ lam : Fin 4, ∀ q ∈ Metric.ball p_c (2 * r_ball),
        pderivE4 lam V q = pderivE4 lam (fun z => ψ z * F z) q := by
  intro V
  have hV_eq_in : ∀ q ∈ Metric.ball p_c (2 * r_ball), V =ᶠ[nhds q] fun z => ψ z * F z := by
    intro q hq
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with z hz
    exact Set.indicator_of_mem hz _
  have hV_cd : ContDiff ℝ 1 V := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ Metric.ball p_c (2 * r_ball)
    · have hqU : q ∈ U := hball_sub (Metric.ball_subset_closedBall hq)
      have hprod : ContDiffAt ℝ 1 (fun z => ψ z * F z) q :=
        hψ.contDiffAt.mul (hF.contDiffAt (hU.mem_nhds hqU))
      exact hprod.congr_of_eventuallyEq (hV_eq_in q hq)
    · simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hq
      have hgt : (7 / 4 : ℝ) * r_ball < ‖q - p_c‖ := by linarith
      have hopen : IsOpen {z : SpacetimePt4 | (7 / 4 : ℝ) * r_ball < ‖z - p_c‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hev0 : V =ᶠ[nhds q] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with z hz
        have hle : (7 / 4 : ℝ) * r_ball ≤ ‖z - p_c‖ := le_of_lt hz
        by_cases hzb : z ∈ Metric.ball p_c (2 * r_ball)
        · dsimp only [V]
          rw [Set.indicator_of_mem hzb, hψ_zero z hle, zero_mul]
        · exact Set.indicator_of_notMem hzb _
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hV_cpt : HasCompactSupport V := by
    refine HasCompactSupport.intro (isCompact_closedBall p_c (2 * r_ball)) fun q hq => ?_
    have hnot : q ∉ Metric.ball p_c (2 * r_ball) := fun hb => hq (Metric.ball_subset_closedBall hb)
    exact Set.indicator_of_notMem hnot _
  refine ⟨hV_cd, hV_cpt, fun lam q hq => ?_⟩
  unfold pderivE4
  rw [(hV_eq_in q hq).fderiv_eq]

/-- Exact algebraic cancellation of all first-derivative curvature terms `DF, DG` in the contracted
divergence of the symmetrized Maxwell stress tensor `maxwellStress4`, assuming only right
antisymmetry, 2nd Bianchi, and vacuum divergence vanishing. -/
private lemma abstract_maxwellStress4_principal_cancel
    {ginv : Fin 4 → Fin 4 → ℝ} (hginv_sym : ∀ a b : Fin 4, ginv a b = ginv b a)
    {F G : Fin 4 → Fin 4 → ℝ}
    (hF_skew : ∀ μ ν : Fin 4, F μ ν = - F ν μ)
    (hG_skew : ∀ μ ν : Fin 4, G μ ν = - G ν μ)
    {DF DG : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hDF_skew : ∀ lam μ ν : Fin 4, DF lam μ ν = - DF lam ν μ)
    (hDG_skew : ∀ lam μ ν : Fin 4, DG lam μ ν = - DG lam ν μ)
    (hDF_bianchi : ∀ lam μ ν : Fin 4, DF lam μ ν + DF μ ν lam + DF ν lam μ = 0)
    (hDG_bianchi : ∀ lam μ ν : Fin 4, DG lam μ ν + DG μ ν lam + DG ν lam μ = 0)
    (hDF_div : ∀ ν : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * DF lam μ ν = 0)
    (hDG_div : ∀ ν : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * DG lam μ ν = 0)
    (ρ : Fin 4) :
    ∑ lam : Fin 4,
      ((1 / 2 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ *
            (DF lam μ ν * G ρ σ + F μ ν * DG lam ρ σ +
             DG lam μ ν * F ρ σ + G μ ν * DF lam ρ σ)) -
       (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ *
            (DF lam μ ν * G κ σ + F μ ν * DG lam κ σ))) = 0 := by
  let P2 := Fin 4 × Fin 4
  have hL2 : ∀ f : P2 → ℝ, (∑ x : Fin 4, ∑ y : Fin 4, f (x, y)) = ∑ q : P2, f q :=
    fun _ => (Fintype.sum_prod_type _).symm
  have hdiv_zero : ∀ (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) (H1 : Fin 4 → Fin 4 → ℝ),
      (∀ ν : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * D1 lam μ ν = 0) →
      (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (D1 lam μ ν * H1 ρ σ)) = 0 := by
    intro D1 H1 hdiv
    let K : P2 → P2 → ℝ := fun lm ns =>
      (ginv ns.1 ns.2 * H1 ρ ns.2) * (ginv lm.1 lm.2 * D1 lm.1 lm.2 ns.1)
    trans (∑ lm : P2, ∑ ns : P2, K lm ns)
    · rw [← hL2]
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [← hL2]
      exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by dsimp [K]; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ns _ => ?_
      dsimp [K]
      rw [← Finset.mul_sum, ← hL2, hdiv ns.1, mul_zero]
  have hbianchi_cancel : ∀ (H1 : Fin 4 → Fin 4 → ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ μ ν : Fin 4, H1 μ ν = - H1 ν μ) →
      (∀ lam μ ν : Fin 4, D2 lam μ ν = - D2 lam ν μ) →
      (∀ lam μ ν : Fin 4, D2 lam μ ν + D2 μ ν lam + D2 ν lam μ = 0) →
      (1 / 2 : ℝ) *
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ * (H1 μ ν * D2 lam ρ σ)) =
      (1 / 4 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ * (H1 μ ν * D2 ρ κ σ)) := by
    intro H1 D2 hH1_sk hD2_sk hD2_bi
    let K1 : P2 → P2 → ℝ := fun mk ns =>
      ginv mk.1 mk.2 * ginv ns.1 ns.2 * (H1 mk.1 ns.1 * D2 mk.2 ρ ns.2)
    have hrelabel :
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ * (H1 μ ν * D2 lam ρ σ)) =
        ∑ mk : P2, ∑ ns : P2, K1 mk ns := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun μ _ => ?_).trans (hL2 _)
      dsimp [K1]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← hL2]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [hginv_sym lam μ]
    have hswap :
        (∑ mk : P2, ∑ ns : P2, K1 mk ns) =
        ∑ mk : P2, ∑ ns : P2,
          ginv mk.1 mk.2 * ginv ns.1 ns.2 * (H1 mk.1 ns.1 * D2 ns.2 mk.2 ρ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mk _ => Finset.sum_congr rfl fun ns _ => ?_
      dsimp [K1]
      rw [hH1_sk ns.1 mk.1, hD2_sk ns.2 ρ mk.2]
      ring
    have hdouble :
        2 * (∑ mk : P2, ∑ ns : P2, K1 mk ns) =
        ∑ mk : P2, ∑ ns : P2,
          ginv mk.1 mk.2 * ginv ns.1 ns.2 * (H1 mk.1 ns.1 * D2 ρ mk.2 ns.2) := by
      have h2 : 2 * (∑ mk : P2, ∑ ns : P2, K1 mk ns) =
          (∑ mk : P2, ∑ ns : P2, K1 mk ns) + (∑ mk : P2, ∑ ns : P2, K1 mk ns) := by ring
      rw [h2]
      conv_lhs => arg 2; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mk _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ns _ => ?_
      dsimp [K1]
      have hbi : D2 mk.2 ρ ns.2 + D2 ns.2 mk.2 ρ = D2 ρ mk.2 ns.2 := by
        have h0 := hD2_bi ρ mk.2 ns.2
        have ha := hD2_sk mk.2 ns.2 ρ
        have hb := hD2_sk ns.2 ρ mk.2
        linarith
      rw [← hbi]
      ring
    have hrhs_P2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ * (H1 μ ν * D2 ρ κ σ)) =
        ∑ mk : P2, ∑ ns : P2,
          ginv mk.1 mk.2 * ginv ns.1 ns.2 * (H1 mk.1 ns.1 * D2 ρ mk.2 ns.2) := by
      rw [← hL2]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [← hL2]
    rw [hrelabel, hrhs_P2, ← hdouble]
    ring
  have hswap_DF_G :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (G μ ν * DF ρ κ σ)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (DF ρ μ ν * G κ σ)) := by
    let K2 : P2 → P2 → ℝ := fun mn ks =>
      ginv mn.1 ks.1 * ginv mn.2 ks.2 * (G mn.1 mn.2 * DF ρ ks.1 ks.2)
    trans (∑ mn : P2, ∑ ks : P2, K2 mn ks)
    · rw [← hL2]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => hL2 (K2 (μ, ν))
    · rw [Finset.sum_comm, ← hL2]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [← hL2]
      refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => ?_
      dsimp [K2]
      rw [hginv_sym κ μ, hginv_sym σ ν]
      ring
  have hsplit_lhs :
      (∑ lam : Fin 4,
        ((1 / 2 : ℝ) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            ginv lam μ * ginv ν σ *
              (DF lam μ ν * G ρ σ + F μ ν * DG lam ρ σ +
               DG lam μ ν * F ρ σ + G μ ν * DF lam ρ σ)) -
         (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            ginv μ κ * ginv ν σ *
              (DF lam μ ν * G κ σ + F μ ν * DG lam κ σ)))) =
      (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (DF lam μ ν * G ρ σ)) +
      (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (F μ ν * DG lam ρ σ)) +
      (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (DG lam μ ν * F ρ σ)) +
      (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (G μ ν * DF lam ρ σ)) -
      (1 / 4 : ℝ) * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (DF ρ μ ν * G κ σ)) -
      (1 / 4 : ℝ) * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (F μ ν * DG ρ κ σ)) := by
    have hdelta : ∀ X : Fin 4 → ℝ,
        (∑ lam : Fin 4, (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) * X lam) =
        (1 / 4 : ℝ) * X ρ := by
      intro X
      have h1 : ∀ lam : Fin 4,
          (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) * X lam =
            if lam = ρ then (1 / 4 : ℝ) * X ρ else 0 := by
        intro lam; split_ifs with h <;> simp [h]
      simp_rw [h1]; simp
    rw [Finset.sum_sub_distrib, hdelta]
    have h4 :
        (∑ lam : Fin 4, (1 / 2 : ℝ) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            ginv lam μ * ginv ν σ *
              (DF lam μ ν * G ρ σ + F μ ν * DG lam ρ σ +
               DG lam μ ν * F ρ σ + G μ ν * DF lam ρ σ))) =
        (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ * (DF lam μ ν * G ρ σ)) +
        (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ * (F μ ν * DG lam ρ σ)) +
        (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ * (DG lam μ ν * F ρ σ)) +
        (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ * (G μ ν * DF lam ρ σ)) := by
      rw [← Finset.mul_sum]
      have h_in : ∀ lam : Fin 4,
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            ginv lam μ * ginv ν σ *
              (DF lam μ ν * G ρ σ + F μ ν * DG lam ρ σ +
               DG lam μ ν * F ρ σ + G μ ν * DF lam ρ σ)) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ginv lam μ * ginv ν σ * (DF lam μ ν * G ρ σ)) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ginv lam μ * ginv ν σ * (F μ ν * DG lam ρ σ)) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ginv lam μ * ginv ν σ * (DG lam μ ν * F ρ σ)) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ginv lam μ * ginv ν σ * (G μ ν * DF lam ρ σ)) := by
        intro lam
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun σ _ => by ring
      simp_rw [h_in, Finset.sum_add_distrib]
      ring
    have h2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ * (DF ρ μ ν * G κ σ + F μ ν * DG ρ κ σ)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ * (DF ρ μ ν * G κ σ)) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ * (F μ ν * DG ρ κ σ)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [h4, h2]
    ring
  rw [hsplit_lhs,
    hdiv_zero DF G hDF_div,
    hdiv_zero DG F hDG_div,
    hbianchi_cancel F DG hF_skew hDG_skew hDG_bianchi,
    hbianchi_cancel G DF hG_skew hDF_skew hDF_bianchi,
    hswap_DF_G]
  ring

/-- Explicit trace-power pointwise `dτ`-coercivity of `belRobinsonCurrent4` with continuous positive
coefficient `κ(p) / (8 (tr h_cov(p))^4)`. -/
private lemma belRobinsonCurrent4_trace_coercivity {g4 : Sym2Field4} {U : Set SpacetimePt4}
    {τ : SpacetimePt4 → ℝ} (hlor : IsLorentzianMetric4 g4 U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {p : SpacetimePt4} (hp : p ∈ U) :
    0 < (∑ α : Fin 4, observerHCov4 g4 τ p α α) ∧
    (timeGradNorm4 g4 τ p / (8 * (∑ α : Fin 4, observerHCov4 g4 τ p α α) ^ 4)) *
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (riemannCov4 g4 p α β μ ν) ^ 2) ≤
      ∑ lam : Fin 4, belRobinsonCurrent4 g4 τ p lam * pderivE4 lam τ p := by
  obtain ⟨hκ_pos, _, _, _, hmul_one⟩ := observerU4_identities hlor htimelike hp
  obtain ⟨hHCov_pos, _⟩ := observerH_posDef hlor htimelike hp
  obtain ⟨L, hH_LL, hL_unit, hJ_coerc⟩ :=
    (belRobinsonCurrent4_positivity_and_coercivity hlor htimelike hp).2
  let TrH : ℝ := ∑ α : Fin 4, observerHCov4 g4 τ p α α
  have hTrH_pos : 0 < TrH := by
    refine Finset.sum_pos (fun α _ => ?_) Finset.univ_nonempty
    let eα : Fin 4 → ℝ := Pi.single α 1
    have he_ne : eα ≠ 0 := by
      intro h0
      have : eα α = 0 := congrFun h0 α
      simp [eα] at this
    have hpos := hHCov_pos.dotProduct_mulVec_pos he_ne
    simpa [star_trivial, eα, dotProduct, Matrix.mulVec, Pi.single_apply] using hpos
  have hL_mul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_unit
  have hLinv_mul : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL_unit
  have hHCov_eq : observerHCov4 g4 τ p = (L⁻¹)ᵀ * L⁻¹ := by
    let B : Matrix (Fin 4) (Fin 4) ℝ := (L⁻¹)ᵀ * L⁻¹
    have hHInv_B : observerHInv4 g4 τ p * B = 1 := by
      dsimp [B]
      rw [hH_LL]
      calc (L * Lᵀ) * ((L⁻¹)ᵀ * L⁻¹)
          = L * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by simp only [Matrix.mul_assoc]
        _ = L * (L⁻¹ * L)ᵀ * L⁻¹ := by rw [← Matrix.transpose_mul]
        _ = L * L⁻¹ := by rw [hLinv_mul, Matrix.transpose_one, Matrix.mul_one]
        _ = 1 := hL_mul_inv
    calc observerHCov4 g4 τ p
        = observerHCov4 g4 τ p * (observerHInv4 g4 τ p * B) := by rw [hHInv_B, Matrix.mul_one]
      _ = (observerHCov4 g4 τ p * observerHInv4 g4 τ p) * B := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hmul_one, Matrix.one_mul]
  have hTrH_Linv : ∑ α : Fin 4, ∑ a : Fin 4, (L⁻¹ a α) ^ 2 = TrH := by
    dsimp [TrH]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hdiag := congrFun (congrFun hHCov_eq α) α
    rw [hdiag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.transpose_apply, sq]
  have h1d : ∀ v : Fin 4 → ℝ,
      ∑ α : Fin 4, (v α) ^ 2 ≤
        TrH * ∑ a : Fin 4, (∑ α : Fin 4, L α a * v α) ^ 2 := by
    intro v
    let w : Fin 4 → ℝ := fun a => ∑ α' : Fin 4, L α' a * v α'
    have hv_rec : ∀ α : Fin 4, v α = ∑ a : Fin 4, L⁻¹ a α * w a := by
      intro α
      dsimp [w]
      have h1 :
          (∑ a : Fin 4, L⁻¹ a α * ∑ α' : Fin 4, L α' a * v α') =
          ∑ α' : Fin 4, (∑ a : Fin 4, L α' a * L⁻¹ a α) * v α' := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]
      have hd : ∀ α' : Fin 4, (∑ a : Fin 4, L α' a * L⁻¹ a α) = if α' = α then 1 else 0 :=
        fun α' => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hL_mul_inv α') α
      simp_rw [hd]; simp
    have hcs : ∀ α : Fin 4,
        (v α) ^ 2 ≤ (∑ a : Fin 4, (L⁻¹ a α) ^ 2) * (∑ a : Fin 4, (w a) ^ 2) := by
      intro α
      rw [hv_rec α]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => L⁻¹ a α) w
    calc ∑ α : Fin 4, (v α) ^ 2
        ≤ ∑ α : Fin 4, (∑ a : Fin 4, (L⁻¹ a α) ^ 2) * (∑ a : Fin 4, (w a) ^ 2) :=
          Finset.sum_le_sum fun α _ => hcs α
      _ = (∑ α : Fin 4, ∑ a : Fin 4, (L⁻¹ a α) ^ 2) * (∑ a : Fin 4, (w a) ^ 2) := by
          rw [← Finset.sum_mul]
      _ = TrH * ∑ a : Fin 4, (w a) ^ 2 := by rw [hTrH_Linv]
  have hTrH_nn : 0 ≤ TrH := le_of_lt hTrH_pos
  have hstep1 :
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (riemannCov4 g4 p α β μ ν) ^ 2) ≤
      TrH * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4,
        (∑ ν : Fin 4, L ν d * riemannCov4 g4 p α β μ ν) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun β _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun μ _ => h1d (fun ν => riemannCov4 g4 p α β μ ν)
  let T1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α β d μ =>
    ∑ ν : Fin 4, L ν d * riemannCov4 g4 p α β μ ν
  have hstep2 :
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4, (T1 α β d μ) ^ 2) ≤
      TrH * (∑ α : Fin 4, ∑ β : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (∑ μ : Fin 4, L μ c * T1 α β d μ) ^ 2) := by
    trans (∑ α : Fin 4, ∑ β : Fin 4, ∑ d : Fin 4, ∑ μ : Fin 4, (T1 α β d μ) ^ 2)
    · exact le_of_eq (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_comm)
    · trans (TrH * ∑ α : Fin 4, ∑ β : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4,
          (∑ μ : Fin 4, L μ c * T1 α β d μ) ^ 2)
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun α _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun β _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => h1d (T1 α β d)
      · exact le_of_eq (congrArg (TrH * ·) (Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_comm))
  let T2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α c d β =>
    ∑ μ : Fin 4, L μ c * T1 α β d μ
  have hstep3 :
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (T2 α c d β) ^ 2) ≤
      TrH * (∑ α : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (∑ β : Fin 4, L β b * T2 α c d β) ^ 2) := by
    trans (∑ α : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ β : Fin 4, (T2 α c d β) ^ 2)
    · refine le_of_eq (Finset.sum_congr rfl fun α _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    · trans (TrH * ∑ α : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4,
          (∑ β : Fin 4, L β b * T2 α c d β) ^ 2)
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun α _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => h1d (T2 α c d)
      · refine le_of_eq (congrArg (TrH * ·) (Finset.sum_congr rfl fun α _ => ?_))
        trans (∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, (∑ β : Fin 4, L β b * T2 α c d β) ^ 2)
        · exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
        · exact Finset.sum_comm
  let T3 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun b c d α =>
    ∑ β : Fin 4, L β b * T2 α c d β
  have hstep4 :
      (∑ α : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (T3 b c d α) ^ 2) ≤
      TrH * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (∑ α : Fin 4, L α a * T3 b c d α) ^ 2) := by
    trans (∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ α : Fin 4, (T3 b c d α) ^ 2)
    · rw [Finset.sum_comm]
      refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    · trans (TrH * ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4,
          (∑ α : Fin 4, L α a * T3 b c d α) ^ 2)
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => h1d (T3 b c d)
      · refine le_of_eq (congrArg (TrH * ·) ?_)
        trans (∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4, (∑ α : Fin 4, L α a * T3 b c d α) ^ 2)
        · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
        · trans (∑ b : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (∑ α : Fin 4, L α a * T3 b c d α) ^ 2)
          · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
          · exact Finset.sum_comm
  have hT3_eq : ∀ a b c d : Fin 4,
      (∑ α : Fin 4, L α a * T3 b c d α) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          L α a * L β b * L μ c * L ν d * riemannCov4 g4 p α β μ ν := by
    intro a b c d
    dsimp [T3, T2, T1]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hcomb :
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (riemannCov4 g4 p α β μ ν) ^ 2) ≤
      TrH ^ 4 * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          L α a * L β b * L μ c * L ν d * riemannCov4 g4 p α β μ ν) ^ 2) := by
    simp_rw [← hT3_eq]
    have h12 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (riemannCov4 g4 p α β μ ν) ^ 2) ≤
        TrH ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (T2 α c d β) ^ 2) := by
      calc _ ≤ TrH * _ := hstep1
        _ ≤ TrH * (TrH * _) := mul_le_mul_of_nonneg_left hstep2 hTrH_nn
        _ = TrH ^ 2 * _ := by ring
    have h123 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (riemannCov4 g4 p α β μ ν) ^ 2) ≤
        TrH ^ 3 * (∑ α : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (T3 b c d α) ^ 2) := by
      calc _ ≤ TrH ^ 2 * _ := h12
        _ ≤ TrH ^ 2 * (TrH * _) := mul_le_mul_of_nonneg_left hstep3 (sq_nonneg TrH)
        _ = TrH ^ 3 * _ := by ring
    calc _ ≤ TrH ^ 3 * _ := h123
      _ ≤ TrH ^ 3 * (TrH * _) := mul_le_mul_of_nonneg_left hstep4 (pow_nonneg hTrH_nn 3)
      _ = TrH ^ 4 * _ := by ring
  refine ⟨hTrH_pos, ?_⟩
  have hTr4_pos : 0 < TrH ^ 4 := pow_pos hTrH_pos 4
  have hdiv :
      (timeGradNorm4 g4 τ p / (8 * TrH ^ 4)) *
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (riemannCov4 g4 p α β μ ν) ^ 2) ≤
      (timeGradNorm4 g4 τ p / 8) *
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            L α a * L β b * L μ c * L ν d * riemannCov4 g4 p α β μ ν) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (div_nonneg (le_of_lt hκ_pos) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (le_of_lt hTr4_pos)))
    have hrhs_eq :
        (timeGradNorm4 g4 τ p / (8 * TrH ^ 4)) *
          (TrH ^ 4 * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              L α a * L β b * L μ c * L ν d * riemannCov4 g4 p α β μ ν) ^ 2)) =
        (timeGradNorm4 g4 τ p / 8) *
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              L α a * L β b * L μ c * L ν d * riemannCov4 g4 p α β μ ν) ^ 2) := by
      field_simp [ne_of_gt hTr4_pos]
    rwa [hrhs_eq] at hmul
  exact le_trans hdiv hJ_coerc

private def BoundedByRiemannSqOn4 (g4 : Sym2Field4) (K : Set SpacetimePt4)
    (Φ : SpacetimePt4 → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K,
    |Φ p| ≤ C * ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (riemannCov4 g4 p α β μ ν) ^ 2

private lemma boundedByRiemannSqOn4_zero (g4 : Sym2Field4) (K : Set SpacetimePt4) :
    BoundedByRiemannSqOn4 g4 K (fun _ => 0) :=
  ⟨0, le_rfl, fun _ _ => by simp⟩

private lemma boundedByRiemannSqOn4_neg {g4 : Sym2Field4} {K : Set SpacetimePt4}
    {Φ : SpacetimePt4 → ℝ} (hΦ : BoundedByRiemannSqOn4 g4 K Φ) :
    BoundedByRiemannSqOn4 g4 K (fun p => - Φ p) := by
  obtain ⟨C, hC, hbd⟩ := hΦ
  exact ⟨C, hC, fun p hp => by rw [abs_neg]; exact hbd p hp⟩

private lemma boundedByRiemannSqOn4_add {g4 : Sym2Field4} {K : Set SpacetimePt4}
    {Φ₁ Φ₂ : SpacetimePt4 → ℝ}
    (h1 : BoundedByRiemannSqOn4 g4 K Φ₁) (h2 : BoundedByRiemannSqOn4 g4 K Φ₂) :
    BoundedByRiemannSqOn4 g4 K (fun p => Φ₁ p + Φ₂ p) := by
  obtain ⟨C1, hC1, hbd1⟩ := h1
  obtain ⟨C2, hC2, hbd2⟩ := h2
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun p hp => ?_⟩
  calc |Φ₁ p + Φ₂ p| ≤ |Φ₁ p| + |Φ₂ p| := abs_add_le _ _
    _ ≤ C1 * _ + C2 * _ := add_le_add (hbd1 p hp) (hbd2 p hp)
    _ = (C1 + C2) * _ := by ring

private lemma boundedByRiemannSqOn4_sub {g4 : Sym2Field4} {K : Set SpacetimePt4}
    {Φ₁ Φ₂ : SpacetimePt4 → ℝ}
    (h1 : BoundedByRiemannSqOn4 g4 K Φ₁) (h2 : BoundedByRiemannSqOn4 g4 K Φ₂) :
    BoundedByRiemannSqOn4 g4 K (fun p => Φ₁ p - Φ₂ p) := by
  simpa [sub_eq_add_neg] using boundedByRiemannSqOn4_add h1 (boundedByRiemannSqOn4_neg h2)

private lemma boundedByRiemannSqOn4_finset_sum {ι : Type*} (s : Finset ι)
    {g4 : Sym2Field4} {K : Set SpacetimePt4} {Φ : ι → SpacetimePt4 → ℝ}
    (h : ∀ i ∈ s, BoundedByRiemannSqOn4 g4 K (Φ i)) :
    BoundedByRiemannSqOn4 g4 K (fun p => ∑ i ∈ s, Φ i p) := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using boundedByRiemannSqOn4_zero g4 K
  | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact boundedByRiemannSqOn4_add (h a (Finset.mem_cons_self a s))
        (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma boundedByRiemannSqOn4_mul_cont {g4 : Sym2Field4} {K : Set SpacetimePt4}
    (hK : IsCompact K) {f Φ : SpacetimePt4 → ℝ}
    (hf : ContinuousOn f K) (hΦ : BoundedByRiemannSqOn4 g4 K Φ) :
    BoundedByRiemannSqOn4 g4 K (fun p => f p * Φ p) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨C, hC, hbd⟩ := hΦ
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  refine ⟨M' * C, mul_nonneg hM'_nn hC, fun p hp => ?_⟩
  have hf_le : |f p| ≤ M' := le_trans (by simpa [Real.norm_eq_abs] using hM p hp) (le_max_left _ _)
  have hR_nn : 0 ≤ ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (riemannCov4 g4 p α β μ ν) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_mul]
  calc |f p| * |Φ p|
      ≤ M' * (C * ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (riemannCov4 g4 p α β μ ν) ^ 2) :=
        mul_le_mul hf_le (hbd p hp) (abs_nonneg _) hM'_nn
    _ = (M' * C) * _ := by ring

private lemma abs_mul_le_of_sq_le4 {x y S : ℝ} (hx : x ^ 2 ≤ S) (hy : y ^ 2 ≤ S) :
    |x * y| ≤ 1 * S := by
  rw [one_mul, abs_le]
  constructor
  · nlinarith [sq_nonneg (x + y)]
  · nlinarith [sq_nonneg (x - y)]

private lemma abs_mul_le_quad_sum4 (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (α₁ β₁ μ₁ ν₁ α₂ β₂ μ₂ ν₂ : Fin 4) :
    |R α₁ β₁ μ₁ ν₁ * R α₂ β₂ μ₂ ν₂| ≤
      1 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (R α β μ ν) ^ 2 := by
  have hsingle : ∀ a b c d : Fin 4,
      (R a b c d) ^ 2 ≤
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (R α β μ ν) ^ 2 := by
    intro a b c d
    have h4 : (R a b c d) ^ 2 ≤ ∑ ν : Fin 4, (R a b c ν) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ d)
    have h3 : (∑ ν : Fin 4, (R a b c ν) ^ 2) ≤
        ∑ μ : Fin 4, ∑ ν : Fin 4, (R a b μ ν) ^ 2 :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    have h2 : (∑ μ : Fin 4, ∑ ν : Fin 4, (R a b μ ν) ^ 2) ≤
        ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (R a β μ ν) ^ 2 :=
      Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ b)
    have h1 : (∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (R a β μ ν) ^ 2) ≤
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (R α β μ ν) ^ 2 :=
      Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)
    exact le_trans h4 (le_trans h3 (le_trans h2 h1))
  exact abs_mul_le_of_sq_le4 (hsingle α₁ β₁ μ₁ ν₁) (hsingle α₂ β₂ μ₂ ν₂)

private lemma boundedByRiemannSqOn4_atom (g4 : Sym2Field4) (K : Set SpacetimePt4)
    (α₁ β₁ μ₁ ν₁ α₂ β₂ μ₂ ν₂ : Fin 4) :
    BoundedByRiemannSqOn4 g4 K (fun p =>
      riemannCov4 g4 p α₁ β₁ μ₁ ν₁ * riemannCov4 g4 p α₂ β₂ μ₂ ν₂) :=
  ⟨1, zero_le_one, fun p _ =>
    abs_mul_le_quad_sum4 (riemannCov4 g4 p) α₁ β₁ μ₁ ν₁ α₂ β₂ μ₂ ν₂⟩

private lemma boundedByRiemannSqOn4_congr {g4 : Sym2Field4} {K : Set SpacetimePt4}
    {Φ₁ Φ₂ : SpacetimePt4 → ℝ} (heq : ∀ p ∈ K, Φ₁ p = Φ₂ p)
    (h1 : BoundedByRiemannSqOn4 g4 K Φ₁) :
    BoundedByRiemannSqOn4 g4 K Φ₂ := by
  obtain ⟨C, hC, hbd⟩ := h1
  exact ⟨C, hC, fun p hp => by rw [← heq p hp]; exact hbd p hp⟩

/-- `C¹` smoothness of `belRobinsonCurrent4`, `observerU4`, and `timeGradNorm4` on `U`, together
with uniform quadratic `|R_cov|²` coercivity and divergence bounds on any compact `K ⊆ U`. -/
private lemma contDiffOn_belRobinsonCurrent4_and_bounds
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    {τ : SpacetimePt4 → ℝ}
    (hτ_cd : ContDiffOn ℝ 2 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0) :
    ContDiffOn ℝ 1 (timeGradNorm4 g4 τ) U ∧
    (∀ μ : Fin 4, ContDiffOn ℝ 1 (fun p => timeGradVec4 g4 τ p μ) U) ∧
    (∀ μ : Fin 4, ContDiffOn ℝ 1 (fun p => observerU4 g4 τ p μ) U) ∧
    (∀ α β : Fin 4, ContDiffOn ℝ 1 (fun p => observerHInv4 g4 τ p α β) U) ∧
    (∀ α β μ ν : Fin 4, ContDiffOn ℝ 1 (fun p => riemannCov4 g4 p α β μ ν) U) ∧
    (∀ lam : Fin 4, ContDiffOn ℝ 1 (fun p => belRobinsonCurrent4 g4 τ p lam) U) ∧
    (∀ K : Set SpacetimePt4, IsCompact K → K ⊆ U →
      ∃ (c_coerc C_div C_J : ℝ), 0 < c_coerc ∧ 0 ≤ C_div ∧ 0 ≤ C_J ∧
        ∀ p ∈ K,
          c_coerc * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (riemannCov4 g4 p α β μ ν) ^ 2) ≤
            (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ p lam * pderivE4 lam τ p) ∧
          |∑ lam : Fin 4, pderivE4 lam (fun q => belRobinsonCurrent4 g4 τ q lam) p| ≤
            C_div * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (riemannCov4 g4 p α β μ ν) ^ 2) ∧
          |∑ lam : Fin 4, belRobinsonCurrent4 g4 τ p lam * pderivE4 lam τ p| ≤
            C_J * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (riemannCov4 g4 p α β μ ν) ^ 2)) := by
  have hlor := hvac.lorentzian
  have hginv3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => (g4 p)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg4 fun p hp => ne_of_lt (hlor.det_neg p hp)
  have hginv1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun p => (g4 p)⁻¹ α β) U :=
    fun α β => (hginv3 α β).of_le (by decide)
  have hdτ1 : ∀ α : Fin 4, ContDiffOn ℝ 1 (pderivE4 α τ) U :=
    fun α => contDiffOn_pderivE4 hU (n := 1) hτ_cd α
  have hS1 : ContDiffOn ℝ 1
      (fun p => - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p) U :=
    ContDiffOn.neg (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
      ((hginv1 α β).mul (hdτ1 α)).mul (hdτ1 β))
  have hκ_cd : ContDiffOn ℝ 1 (timeGradNorm4 g4 τ) U :=
    hS1.sqrt fun p hp => ne_of_gt (neg_pos.mpr (htimelike p hp))
  have hκ_ne : ∀ p ∈ U, timeGradNorm4 g4 τ p ≠ 0 :=
    fun p hp => ne_of_gt (observerU4_identities hlor htimelike hp).1
  have hT_cd : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun p => timeGradVec4 g4 τ p μ) U :=
    fun μ => ContDiffOn.neg (ContDiffOn.sum fun ν _ => (hginv1 μ ν).mul (hdτ1 ν))
  have hu_cd : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun p => observerU4 g4 τ p μ) U :=
    fun μ => (hT_cd μ).div hκ_cd hκ_ne
  have hHInv_cd : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun p => observerHInv4 g4 τ p α β) U :=
    fun α β => (hginv1 α β).add ((contDiffOn_const.mul (hu_cd α)).mul (hu_cd β))
  obtain ⟨hΓ2, hR1⟩ := contDiffOn_christoffel4_and_riemann4 hU hg4 hlor
  have hg1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun p => g4 p α β) U :=
    fun α β => (hg4 α β).of_le (by decide)
  have hRcov_cd : ∀ α β μ ν : Fin 4, ContDiffOn ℝ 1 (fun p => riemannCov4 g4 p α β μ ν) U :=
    fun α β μ ν => ContDiffOn.sum fun ρ _ => (hg1 α ρ).mul (hR1 ρ β μ ν)
  have hMS_cd : ∀ α β α' β' lam ρ : Fin 4,
      ContDiffOn ℝ 1
        (fun p => maxwellStress4 g4 p (riemannCov4 g4 p α β) (riemannCov4 g4 p α' β') lam ρ) U := by
    intro α β α' β' lam ρ
    unfold maxwellStress4
    refine (contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ContDiffOn.sum fun σ _ => ((hginv1 lam μ).mul (hginv1 ν σ)).mul
        (((hRcov_cd α β μ ν).mul (hRcov_cd α' β' ρ σ)).add
         ((hRcov_cd α' β' μ ν).mul (hRcov_cd α β ρ σ))))).sub ?_
    exact contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ContDiffOn.sum fun κ _ => ContDiffOn.sum fun σ _ =>
        (((hginv1 μ κ).mul (hginv1 ν σ)).mul (hRcov_cd α β μ ν)).mul (hRcov_cd α' β' κ σ))
  have hJ_cd : ∀ lam : Fin 4, ContDiffOn ℝ 1 (fun p => belRobinsonCurrent4 g4 τ p lam) U := by
    intro lam
    unfold belRobinsonCurrent4
    exact ContDiffOn.neg (ContDiffOn.sum fun α _ => ContDiffOn.sum fun α' _ =>
      ContDiffOn.sum fun β _ => ContDiffOn.sum fun β' _ => ContDiffOn.sum fun ρ _ =>
        (((hHInv_cd α α').mul (hHInv_cd β β')).mul (hu_cd ρ)).mul (hMS_cd α β α' β' lam ρ))
  refine ⟨hκ_cd, hT_cd, hu_cd, hHInv_cd, hRcov_cd, hJ_cd, ?_⟩
  intro K hK hKU
  have hc_coerc_ex : ∃ c_coerc > 0, ∀ p ∈ K,
      c_coerc * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (riemannCov4 g4 p α β μ ν) ^ 2) ≤
      ∑ lam : Fin 4, belRobinsonCurrent4 g4 τ p lam * pderivE4 lam τ p := by
    by_cases hKne : K.Nonempty
    · let φ_c : SpacetimePt4 → ℝ := fun p =>
        timeGradNorm4 g4 τ p / (8 * (∑ α : Fin 4, observerHCov4 g4 τ p α α) ^ 4)
      have hHCov_cont : ∀ α β : Fin 4, ContinuousOn (fun p => observerHCov4 g4 τ p α β) U := by
        intro α β
        have h1 : ContDiffOn ℝ 1 (fun p => observerHCov4 g4 τ p α β) U :=
          (hg1 α β).add (((contDiffOn_const.div (hκ_cd.pow 2)
            (fun p hp => pow_ne_zero 2 (hκ_ne p hp))).mul (hdτ1 α)).mul (hdτ1 β))
        exact h1.continuousOn
      have hφ_cont : ContinuousOn φ_c U := by
        refine hκ_cd.continuousOn.div
          (continuousOn_const.mul ((continuousOn_finsetSum Finset.univ fun α _ =>
            hHCov_cont α α).pow 4)) ?_
        intro p hp
        exact mul_ne_zero (by norm_num)
          (pow_ne_zero 4 (ne_of_gt (belRobinsonCurrent4_trace_coercivity hlor htimelike hp).1))
      obtain ⟨p_min, hp_minK, hp_isMin⟩ := hK.exists_isMinOn hKne (hφ_cont.mono hKU)
      have hp_minU : p_min ∈ U := hKU hp_minK
      have hφ_pos : 0 < φ_c p_min :=
        div_pos (observerU4_identities hlor htimelike hp_minU).1
          (mul_pos (by norm_num)
            (pow_pos (belRobinsonCurrent4_trace_coercivity hlor htimelike hp_minU).1 4))
      refine ⟨φ_c p_min, hφ_pos, fun p hp => ?_⟩
      have hle : φ_c p_min ≤ φ_c p := hp_isMin hp
      have hR_nn : 0 ≤ ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (riemannCov4 g4 p α β μ ν) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact le_trans (mul_le_mul_of_nonneg_right hle hR_nn)
        (belRobinsonCurrent4_trace_coercivity hlor htimelike (hKU hp)).2
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1, zero_lt_one, fun _ hp => False.elim hp⟩
  have hMS_bd : ∀ α β α' β' lam ρ : Fin 4,
      BoundedByRiemannSqOn4 g4 K
        (fun p => maxwellStress4 g4 p (riemannCov4 g4 p α β) (riemannCov4 g4 p α' β') lam ρ) := by
    intro α β α' β' lam ρ
    refine boundedByRiemannSqOn4_sub
      (boundedByRiemannSqOn4_mul_cont hK continuousOn_const
        (boundedByRiemannSqOn4_finset_sum Finset.univ fun μ _ =>
          boundedByRiemannSqOn4_finset_sum Finset.univ fun ν _ =>
            boundedByRiemannSqOn4_finset_sum Finset.univ fun σ _ =>
              boundedByRiemannSqOn4_mul_cont hK
                (((hginv1 lam μ).continuousOn.mul (hginv1 ν σ).continuousOn).mono hKU)
                (boundedByRiemannSqOn4_add
                  (boundedByRiemannSqOn4_atom g4 K α β μ ν α' β' ρ σ)
                  (boundedByRiemannSqOn4_atom g4 K α' β' μ ν α β ρ σ))))
      (boundedByRiemannSqOn4_mul_cont hK continuousOn_const
        (boundedByRiemannSqOn4_finset_sum Finset.univ fun μ _ =>
          boundedByRiemannSqOn4_finset_sum Finset.univ fun ν _ =>
            boundedByRiemannSqOn4_finset_sum Finset.univ fun κ _ =>
              boundedByRiemannSqOn4_finset_sum Finset.univ fun σ _ =>
                boundedByRiemannSqOn4_congr (fun p _ => by dsimp only [Pi.mul_apply]; ring)
                  (boundedByRiemannSqOn4_mul_cont hK
                    (((hginv1 μ κ).continuousOn.mul (hginv1 ν σ).continuousOn).mono hKU)
                    (boundedByRiemannSqOn4_atom g4 K α β μ ν α' β' κ σ))))
  have hJdτ_bd : BoundedByRiemannSqOn4 g4 K
      (fun p => ∑ lam : Fin 4, belRobinsonCurrent4 g4 τ p lam * pderivE4 lam τ p) := by
    refine boundedByRiemannSqOn4_finset_sum Finset.univ fun lam _ => ?_
    have hJ_lam : BoundedByRiemannSqOn4 g4 K (fun p => belRobinsonCurrent4 g4 τ p lam) :=
      boundedByRiemannSqOn4_neg
        (boundedByRiemannSqOn4_finset_sum Finset.univ fun α _ =>
          boundedByRiemannSqOn4_finset_sum Finset.univ fun α' _ =>
            boundedByRiemannSqOn4_finset_sum Finset.univ fun β _ =>
              boundedByRiemannSqOn4_finset_sum Finset.univ fun β' _ =>
                boundedByRiemannSqOn4_finset_sum Finset.univ fun ρ _ =>
                  boundedByRiemannSqOn4_mul_cont hK
                    ((((hHInv_cd α α').continuousOn.mul (hHInv_cd β β').continuousOn).mul
                      (hu_cd ρ).continuousOn).mono hKU)
                    (hMS_bd α β α' β' lam ρ))
    have hcomm : ∀ p ∈ K,
        pderivE4 lam τ p * belRobinsonCurrent4 g4 τ p lam =
          belRobinsonCurrent4 g4 τ p lam * pderivE4 lam τ p := fun _ _ => mul_comm _ _
    exact boundedByRiemannSqOn4_congr hcomm
      (boundedByRiemannSqOn4_mul_cont hK ((hdτ1 lam).continuousOn.mono hKU) hJ_lam)
  let LΓ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → SpacetimePt4 → ℝ :=
    fun α β lam μ ν p =>
      ∑ κ : Fin 4,
        (christoffel4 g4 p κ lam α * riemannCov4 g4 p κ β μ ν +
         christoffel4 g4 p κ lam β * riemannCov4 g4 p α κ μ ν +
         christoffel4 g4 p κ lam μ * riemannCov4 g4 p α β κ ν +
         christoffel4 g4 p κ lam ν * riemannCov4 g4 p α β μ κ)
  have hΓ_cont : ∀ κ lam α : Fin 4, ContinuousOn (fun p => christoffel4 g4 p κ lam α) K :=
    fun κ lam α => (hΓ2 κ lam α).continuousOn.mono hKU
  have hLΓ_mul_right : ∀ α β lam μ ν α₂ β₂ μ₂ ν₂ : Fin 4,
      BoundedByRiemannSqOn4 g4 K
        (fun p => LΓ α β lam μ ν p * riemannCov4 g4 p α₂ β₂ μ₂ ν₂) := by
    intro α β lam μ ν α₂ β₂ μ₂ ν₂
    have heq : ∀ p ∈ K,
        (∑ κ : Fin 4,
          (christoffel4 g4 p κ lam α * (riemannCov4 g4 p κ β μ ν * riemannCov4 g4 p α₂ β₂ μ₂ ν₂) +
           christoffel4 g4 p κ lam β * (riemannCov4 g4 p α κ μ ν * riemannCov4 g4 p α₂ β₂ μ₂ ν₂) +
           christoffel4 g4 p κ lam μ * (riemannCov4 g4 p α β κ ν * riemannCov4 g4 p α₂ β₂ μ₂ ν₂) +
           christoffel4 g4 p κ lam ν * (riemannCov4 g4 p α β μ κ * riemannCov4 g4 p α₂ β₂ μ₂ ν₂))) =
        LΓ α β lam μ ν p * riemannCov4 g4 p α₂ β₂ μ₂ ν₂ := by
      intro p _; dsimp [LΓ]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun κ _ => by ring
    refine boundedByRiemannSqOn4_congr heq (boundedByRiemannSqOn4_finset_sum Finset.univ fun κ _ => ?_)
    exact boundedByRiemannSqOn4_add
      (boundedByRiemannSqOn4_add
        (boundedByRiemannSqOn4_add
          (boundedByRiemannSqOn4_mul_cont hK (hΓ_cont κ lam α) (boundedByRiemannSqOn4_atom g4 K κ β μ ν α₂ β₂ μ₂ ν₂))
          (boundedByRiemannSqOn4_mul_cont hK (hΓ_cont κ lam β) (boundedByRiemannSqOn4_atom g4 K α κ μ ν α₂ β₂ μ₂ ν₂)))
        (boundedByRiemannSqOn4_mul_cont hK (hΓ_cont κ lam μ) (boundedByRiemannSqOn4_atom g4 K α β κ ν α₂ β₂ μ₂ ν₂)))
      (boundedByRiemannSqOn4_mul_cont hK (hΓ_cont κ lam ν) (boundedByRiemannSqOn4_atom g4 K α β μ κ α₂ β₂ μ₂ ν₂))
  have hLΓ_mul_left : ∀ α₁ β₁ μ₁ ν₁ α β lam μ ν : Fin 4,
      BoundedByRiemannSqOn4 g4 K
        (fun p => riemannCov4 g4 p α₁ β₁ μ₁ ν₁ * LΓ α β lam μ ν p) := by
    intro α₁ β₁ μ₁ ν₁ α β lam μ ν
    exact boundedByRiemannSqOn4_congr (fun _ _ => mul_comm _ _)
      (hLΓ_mul_right α β lam μ ν α₁ β₁ μ₁ ν₁)
  have hdginv_cont : ∀ lam a b : Fin 4,
      ContinuousOn (pderivE4 lam (fun q => (g4 q)⁻¹ a b)) K :=
    fun lam a b => (contDiffOn_pderivE4 hU (n := 0) (hginv1 a b) lam).continuousOn.mono hKU
  have hdiv_MS_bd : ∀ α β α' β' ρ : Fin 4,
      BoundedByRiemannSqOn4 g4 K
        (fun p => ∑ lam : Fin 4,
          pderivE4 lam
            (fun q => maxwellStress4 g4 q (riemannCov4 g4 q α β) (riemannCov4 g4 q α' β') lam ρ) p) := by
    intro α β α' β' ρ
    let E_MS : SpacetimePt4 → ℝ := fun p =>
      ∑ lam : Fin 4,
        ((1 / 2 : ℝ) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            ((pderivE4 lam (fun q => (g4 q)⁻¹ lam μ) p * (g4 p)⁻¹ ν σ +
              (g4 p)⁻¹ lam μ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
              (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α' β' μ ν * riemannCov4 g4 p α β ρ σ) +
             (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              (LΓ α β lam μ ν p * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α β μ ν * LΓ α' β' lam ρ σ p +
               LΓ α' β' lam μ ν p * riemannCov4 g4 p α β ρ σ +
               riemannCov4 g4 p α' β' μ ν * LΓ α β lam ρ σ p))) -
         (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            ((pderivE4 lam (fun q => (g4 q)⁻¹ μ κ) p * (g4 p)⁻¹ ν σ +
              (g4 p)⁻¹ μ κ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
              (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' κ σ) +
             (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
              (LΓ α β lam μ ν p * riemannCov4 g4 p α' β' κ σ +
               riemannCov4 g4 p α β μ ν * LΓ α' β' lam κ σ p))))
    have hE_bd : BoundedByRiemannSqOn4 g4 K E_MS := by
      refine boundedByRiemannSqOn4_finset_sum Finset.univ fun lam _ => ?_
      refine boundedByRiemannSqOn4_sub
        (boundedByRiemannSqOn4_mul_cont hK continuousOn_const
          (boundedByRiemannSqOn4_finset_sum Finset.univ fun μ _ =>
            boundedByRiemannSqOn4_finset_sum Finset.univ fun ν _ =>
              boundedByRiemannSqOn4_finset_sum Finset.univ fun σ _ => ?_))
        (boundedByRiemannSqOn4_mul_cont hK continuousOn_const
          (boundedByRiemannSqOn4_finset_sum Finset.univ fun μ _ =>
            boundedByRiemannSqOn4_finset_sum Finset.univ fun ν _ =>
              boundedByRiemannSqOn4_finset_sum Finset.univ fun κ _ =>
                boundedByRiemannSqOn4_finset_sum Finset.univ fun σ _ => ?_))
      · exact boundedByRiemannSqOn4_add
          (boundedByRiemannSqOn4_mul_cont hK
            (((hdginv_cont lam lam μ).mul ((hginv1 ν σ).continuousOn.mono hKU)).add
             (((hginv1 lam μ).continuousOn.mono hKU).mul (hdginv_cont lam ν σ)))
            (boundedByRiemannSqOn4_add
              (boundedByRiemannSqOn4_atom g4 K α β μ ν α' β' ρ σ)
              (boundedByRiemannSqOn4_atom g4 K α' β' μ ν α β ρ σ)))
          (boundedByRiemannSqOn4_mul_cont hK
            (((hginv1 lam μ).continuousOn.mul (hginv1 ν σ).continuousOn).mono hKU)
            (boundedByRiemannSqOn4_add
              (boundedByRiemannSqOn4_add
                (boundedByRiemannSqOn4_add
                  (hLΓ_mul_right α β lam μ ν α' β' ρ σ)
                  (hLΓ_mul_left α β μ ν α' β' lam ρ σ))
                (hLΓ_mul_right α' β' lam μ ν α β ρ σ))
              (hLΓ_mul_left α' β' μ ν α β lam ρ σ)))
      · exact boundedByRiemannSqOn4_add
          (boundedByRiemannSqOn4_mul_cont hK
            (((hdginv_cont lam μ κ).mul ((hginv1 ν σ).continuousOn.mono hKU)).add
             (((hginv1 μ κ).continuousOn.mono hKU).mul (hdginv_cont lam ν σ)))
            (boundedByRiemannSqOn4_atom g4 K α β μ ν α' β' κ σ))
          (boundedByRiemannSqOn4_mul_cont hK
            (((hginv1 μ κ).continuousOn.mul (hginv1 ν σ).continuousOn).mono hKU)
            (boundedByRiemannSqOn4_add
              (hLΓ_mul_right α β lam μ ν α' β' κ σ)
              (hLΓ_mul_left α β μ ν α' β' lam κ σ)))
    refine boundedByRiemannSqOn4_congr (fun p hpK => ?_) hE_bd
    have hp : p ∈ U := hKU hpK
    have hginv_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b) p :=
      fun a b => differentiableAt_of_contDiffOn hU le_rfl (hginv1 a b) hp
    have hRcov_diff : ∀ a b c d : Fin 4, DifferentiableAt ℝ (fun q => riemannCov4 g4 q a b c d) p :=
      fun a b c d => differentiableAt_of_contDiffOn hU le_rfl (hRcov_cd a b c d) hp
    have hpderiv_Rcov : ∀ a b lam c d : Fin 4,
        pderivE4 lam (fun q => riemannCov4 g4 q a b c d) p =
          covDerivRiemannCov4 g4 p lam a b c d + LΓ a b lam c d p := by
      intro a b lam c d
      unfold covDerivRiemannCov4
      dsimp [LΓ]
      ring
    have hlam_exp : ∀ lam : Fin 4,
        pderivE4 lam
          (fun q => maxwellStress4 g4 q (riemannCov4 g4 q α β) (riemannCov4 g4 q α' β') lam ρ) p =
        ((1 / 2 : ℝ) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              (covDerivRiemannCov4 g4 p lam α β μ ν * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α β μ ν * covDerivRiemannCov4 g4 p lam α' β' ρ σ +
               covDerivRiemannCov4 g4 p lam α' β' μ ν * riemannCov4 g4 p α β ρ σ +
               riemannCov4 g4 p α' β' μ ν * covDerivRiemannCov4 g4 p lam α β ρ σ)) -
         (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
              (covDerivRiemannCov4 g4 p lam α β μ ν * riemannCov4 g4 p α' β' κ σ +
               riemannCov4 g4 p α β μ ν * covDerivRiemannCov4 g4 p lam α' β' κ σ))) +
        ((1 / 2 : ℝ) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            ((pderivE4 lam (fun q => (g4 q)⁻¹ lam μ) p * (g4 p)⁻¹ ν σ +
              (g4 p)⁻¹ lam μ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
              (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α' β' μ ν * riemannCov4 g4 p α β ρ σ) +
             (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              (LΓ α β lam μ ν p * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α β μ ν * LΓ α' β' lam ρ σ p +
               LΓ α' β' lam μ ν p * riemannCov4 g4 p α β ρ σ +
               riemannCov4 g4 p α' β' μ ν * LΓ α β lam ρ σ p))) -
         (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            ((pderivE4 lam (fun q => (g4 q)⁻¹ μ κ) p * (g4 p)⁻¹ ν σ +
              (g4 p)⁻¹ μ κ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
              (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' κ σ) +
             (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
              (LΓ α β lam μ ν p * riemannCov4 g4 p α' β' κ σ +
               riemannCov4 g4 p α β μ ν * LΓ α' β' lam κ σ p)))) := by
      intro lam
      unfold maxwellStress4
      let ginv_q : Fin 4 → Fin 4 → SpacetimePt4 → ℝ := fun a b q => (g4 q)⁻¹ a b
      have hginv_q_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (ginv_q a b) p := hginv_diff
      have hterm1 :
          pderivE4 lam (fun q =>
            (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 q)⁻¹ lam μ * (g4 q)⁻¹ ν σ *
                (riemannCov4 g4 q α β μ ν * riemannCov4 g4 q α' β' ρ σ +
                 riemannCov4 g4 q α' β' μ ν * riemannCov4 g4 q α β ρ σ)) p =
          (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (((pderivE4 lam (fun q => (g4 q)⁻¹ lam μ) p * (g4 p)⁻¹ ν σ +
               (g4 p)⁻¹ lam μ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
               (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' ρ σ +
                riemannCov4 g4 p α' β' μ ν * riemannCov4 g4 p α β ρ σ)) +
             ((g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ) *
              ((covDerivRiemannCov4 g4 p lam α β μ ν + LΓ α β lam μ ν p) * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α β μ ν * (covDerivRiemannCov4 g4 p lam α' β' ρ σ + LΓ α' β' lam ρ σ p) +
               (covDerivRiemannCov4 g4 p lam α' β' μ ν + LΓ α' β' lam μ ν p) * riemannCov4 g4 p α β ρ σ +
               riemannCov4 g4 p α' β' μ ν * (covDerivRiemannCov4 g4 p lam α β ρ σ + LΓ α β lam ρ σ p))) := by
        change pderivE4 lam (fun q =>
            (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (ginv_q lam μ q * ginv_q ν σ q) *
                (riemannCov4 g4 q α β μ ν * riemannCov4 g4 q α' β' ρ σ +
                 riemannCov4 g4 q α' β' μ ν * riemannCov4 g4 q α β ρ σ)) p = _
        rw [pderivE4_const_mul,
          pderivE4_finset_sum Finset.univ fun μ _ =>
            DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun σ _ =>
              ((hginv_q_diff lam μ).fun_mul (hginv_q_diff ν σ)).fun_mul
                (((hRcov_diff α β μ ν).fun_mul (hRcov_diff α' β' ρ σ)).fun_add
                 ((hRcov_diff α' β' μ ν).fun_mul (hRcov_diff α β ρ σ)))]
        congr 1
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderivE4_finset_sum Finset.univ fun ν _ =>
          DifferentiableAt.fun_sum fun σ _ =>
            ((hginv_q_diff lam μ).fun_mul (hginv_q_diff ν σ)).fun_mul
              (((hRcov_diff α β μ ν).fun_mul (hRcov_diff α' β' ρ σ)).fun_add
               ((hRcov_diff α' β' μ ν).fun_mul (hRcov_diff α β ρ σ)))]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [pderivE4_finset_sum Finset.univ fun σ _ =>
          ((hginv_q_diff lam μ).fun_mul (hginv_q_diff ν σ)).fun_mul
            (((hRcov_diff α β μ ν).fun_mul (hRcov_diff α' β' ρ σ)).fun_add
             ((hRcov_diff α' β' μ ν).fun_mul (hRcov_diff α β ρ σ)))]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [pderivE4_mul ((hginv_q_diff lam μ).fun_mul (hginv_q_diff ν σ))
              (((hRcov_diff α β μ ν).fun_mul (hRcov_diff α' β' ρ σ)).fun_add
               ((hRcov_diff α' β' μ ν).fun_mul (hRcov_diff α β ρ σ))),
          pderivE4_mul (hginv_q_diff lam μ) (hginv_q_diff ν σ),
          pderivE4_add ((hRcov_diff α β μ ν).fun_mul (hRcov_diff α' β' ρ σ))
            ((hRcov_diff α' β' μ ν).fun_mul (hRcov_diff α β ρ σ)),
          pderivE4_mul (hRcov_diff α β μ ν) (hRcov_diff α' β' ρ σ),
          pderivE4_mul (hRcov_diff α' β' μ ν) (hRcov_diff α β ρ σ),
          hpderiv_Rcov α β lam μ ν, hpderiv_Rcov α' β' lam ρ σ,
          hpderiv_Rcov α' β' lam μ ν, hpderiv_Rcov α β lam ρ σ]
        dsimp [ginv_q]
        ring
      have hterm2 :
          pderivE4 lam (fun q =>
            ((1 / 4 : ℝ) * (if lam = ρ then 1 else 0)) *
              ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 q)⁻¹ μ κ * (g4 q)⁻¹ ν σ *
                  riemannCov4 g4 q α β μ ν * riemannCov4 g4 q α' β' κ σ) p =
          ((1 / 4 : ℝ) * (if lam = ρ then 1 else 0)) *
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (((pderivE4 lam (fun q => (g4 q)⁻¹ μ κ) p * (g4 p)⁻¹ ν σ +
                 (g4 p)⁻¹ μ κ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
                (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' κ σ)) +
               ((g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ) *
                ((covDerivRiemannCov4 g4 p lam α β μ ν + LΓ α β lam μ ν p) * riemannCov4 g4 p α' β' κ σ +
                 riemannCov4 g4 p α β μ ν * (covDerivRiemannCov4 g4 p lam α' β' κ σ + LΓ α' β' lam κ σ p))) := by
        change pderivE4 lam (fun q =>
            ((1 / 4 : ℝ) * (if lam = ρ then 1 else 0)) *
              ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                ginv_q μ κ q * ginv_q ν σ q *
                  riemannCov4 g4 q α β μ ν * riemannCov4 g4 q α' β' κ σ) p = _
        rw [pderivE4_const_mul,
          pderivE4_finset_sum Finset.univ fun μ _ =>
            DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun κ _ =>
              DifferentiableAt.fun_sum fun σ _ =>
                (((hginv_q_diff μ κ).fun_mul (hginv_q_diff ν σ)).fun_mul
                  (hRcov_diff α β μ ν)).fun_mul (hRcov_diff α' β' κ σ)]
        congr 1
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderivE4_finset_sum Finset.univ fun ν _ =>
          DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun σ _ =>
            (((hginv_q_diff μ κ).fun_mul (hginv_q_diff ν σ)).fun_mul
              (hRcov_diff α β μ ν)).fun_mul (hRcov_diff α' β' κ σ)]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [pderivE4_finset_sum Finset.univ fun κ _ =>
          DifferentiableAt.fun_sum fun σ _ =>
            (((hginv_q_diff μ κ).fun_mul (hginv_q_diff ν σ)).fun_mul
              (hRcov_diff α β μ ν)).fun_mul (hRcov_diff α' β' κ σ)]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [pderivE4_finset_sum Finset.univ fun σ _ =>
          (((hginv_q_diff μ κ).fun_mul (hginv_q_diff ν σ)).fun_mul
            (hRcov_diff α β μ ν)).fun_mul (hRcov_diff α' β' κ σ)]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hrew : (fun q => ginv_q μ κ q * ginv_q ν σ q *
            riemannCov4 g4 q α β μ ν * riemannCov4 g4 q α' β' κ σ) =
            fun q => (ginv_q μ κ q * ginv_q ν σ q) *
              (riemannCov4 g4 q α β μ ν * riemannCov4 g4 q α' β' κ σ) := by
          ext q; ring
        rw [hrew,
          pderivE4_mul ((hginv_q_diff μ κ).fun_mul (hginv_q_diff ν σ))
            ((hRcov_diff α β μ ν).fun_mul (hRcov_diff α' β' κ σ)),
          pderivE4_mul (hginv_q_diff μ κ) (hginv_q_diff ν σ),
          pderivE4_mul (hRcov_diff α β μ ν) (hRcov_diff α' β' κ σ),
          hpderiv_Rcov α β lam μ ν, hpderiv_Rcov α' β' lam κ σ]
      have hd1 : DifferentiableAt ℝ (fun q =>
          (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 q)⁻¹ lam μ * (g4 q)⁻¹ ν σ *
              (riemannCov4 g4 q α β μ ν * riemannCov4 g4 q α' β' ρ σ +
               riemannCov4 g4 q α' β' μ ν * riemannCov4 g4 q α β ρ σ)) p :=
        (DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun σ _ =>
            ((hginv_q_diff lam μ).fun_mul (hginv_q_diff ν σ)).fun_mul
              (((hRcov_diff α β μ ν).fun_mul (hRcov_diff α' β' ρ σ)).fun_add
               ((hRcov_diff α' β' μ ν).fun_mul (hRcov_diff α β ρ σ)))).const_mul _
      have hd2 : DifferentiableAt ℝ (fun q =>
          ((1 / 4 : ℝ) * (if lam = ρ then 1 else 0)) *
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 q)⁻¹ μ κ * (g4 q)⁻¹ ν σ *
                riemannCov4 g4 q α β μ ν * riemannCov4 g4 q α' β' κ σ) p :=
        (DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun σ _ =>
            (((hginv_q_diff μ κ).fun_mul (hginv_q_diff ν σ)).fun_mul
              (hRcov_diff α β μ ν)).fun_mul (hRcov_diff α' β' κ σ)).const_mul _
      rw [pderivE4_sub hd1 hd2, hterm1, hterm2]
      have hsplit1 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (((pderivE4 lam (fun q => (g4 q)⁻¹ lam μ) p * (g4 p)⁻¹ ν σ +
               (g4 p)⁻¹ lam μ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
               (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' ρ σ +
                riemannCov4 g4 p α' β' μ ν * riemannCov4 g4 p α β ρ σ)) +
             ((g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ) *
              ((covDerivRiemannCov4 g4 p lam α β μ ν + LΓ α β lam μ ν p) * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α β μ ν * (covDerivRiemannCov4 g4 p lam α' β' ρ σ + LΓ α' β' lam ρ σ p) +
               (covDerivRiemannCov4 g4 p lam α' β' μ ν + LΓ α' β' lam μ ν p) * riemannCov4 g4 p α β ρ σ +
               riemannCov4 g4 p α' β' μ ν * (covDerivRiemannCov4 g4 p lam α β ρ σ + LΓ α β lam ρ σ p)))) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              (covDerivRiemannCov4 g4 p lam α β μ ν * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α β μ ν * covDerivRiemannCov4 g4 p lam α' β' ρ σ +
               covDerivRiemannCov4 g4 p lam α' β' μ ν * riemannCov4 g4 p α β ρ σ +
               riemannCov4 g4 p α' β' μ ν * covDerivRiemannCov4 g4 p lam α β ρ σ)) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            ((pderivE4 lam (fun q => (g4 q)⁻¹ lam μ) p * (g4 p)⁻¹ ν σ +
              (g4 p)⁻¹ lam μ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
              (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α' β' μ ν * riemannCov4 g4 p α β ρ σ) +
             (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              (LΓ α β lam μ ν p * riemannCov4 g4 p α' β' ρ σ +
               riemannCov4 g4 p α β μ ν * LΓ α' β' lam ρ σ p +
               LΓ α' β' lam μ ν p * riemannCov4 g4 p α β ρ σ +
               riemannCov4 g4 p α' β' μ ν * LΓ α β lam ρ σ p))) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun σ _ => by ring
      have hsplit2 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (((pderivE4 lam (fun q => (g4 q)⁻¹ μ κ) p * (g4 p)⁻¹ ν σ +
               (g4 p)⁻¹ μ κ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
              (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' κ σ)) +
             ((g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ) *
              ((covDerivRiemannCov4 g4 p lam α β μ ν + LΓ α β lam μ ν p) * riemannCov4 g4 p α' β' κ σ +
               riemannCov4 g4 p α β μ ν * (covDerivRiemannCov4 g4 p lam α' β' κ σ + LΓ α' β' lam κ σ p)))) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
              (covDerivRiemannCov4 g4 p lam α β μ ν * riemannCov4 g4 p α' β' κ σ +
               riemannCov4 g4 p α β μ ν * covDerivRiemannCov4 g4 p lam α' β' κ σ)) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            ((pderivE4 lam (fun q => (g4 q)⁻¹ μ κ) p * (g4 p)⁻¹ ν σ +
              (g4 p)⁻¹ μ κ * pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p) *
              (riemannCov4 g4 p α β μ ν * riemannCov4 g4 p α' β' κ σ) +
             (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
              (LΓ α β lam μ ν p * riemannCov4 g4 p α' β' κ σ +
               riemannCov4 g4 p α β μ ν * LΓ α' β' lam κ σ p))) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [hsplit1, hsplit2]
      ring
    have hcancel := abstract_maxwellStress4_principal_cancel
      (ginv := fun a b => (g4 p)⁻¹ a b)
      (fun a b => congrFun (congrFun (g4_mul_inv_of_lorentzian hlor hp).2.2.eq b) a)
      (riemannCov4_skew_right g4 p α β)
      (riemannCov4_skew_right g4 p α' β')
      (fun lam μ ν => covDerivRiemannCov4_skew_right g4 p lam α β μ ν)
      (fun lam μ ν => covDerivRiemannCov4_skew_right g4 p lam α' β' μ ν)
      (fun lam μ ν => covDerivRiemannCov4_second_bianchi hU hg4 hlor hp lam α β μ ν)
      (fun lam μ ν => covDerivRiemannCov4_second_bianchi hU hg4 hlor hp lam α' β' μ ν)
      (covDerivRiemannCov4_vacuum_div_zero hU hg4 hvac hp α β)
      (covDerivRiemannCov4_vacuum_div_zero hU hg4 hvac hp α' β')
      ρ
    dsimp [E_MS]
    simp_rw [hlam_exp]
    rw [Finset.sum_add_distrib, hcancel, zero_add]
  have hdiv_J_bd : BoundedByRiemannSqOn4 g4 K
      (fun p => ∑ lam : Fin 4, pderivE4 lam (fun q => belRobinsonCurrent4 g4 τ q lam) p) := by
    let W_J : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → SpacetimePt4 → ℝ :=
      fun α α' β β' ρ q =>
        observerHInv4 g4 τ q α α' * observerHInv4 g4 τ q β β' * observerU4 g4 τ q ρ
    have hW_cd : ∀ α α' β β' ρ : Fin 4, ContDiffOn ℝ 1 (W_J α α' β β' ρ) U :=
      fun α α' β β' ρ => ((hHInv_cd α α').mul (hHInv_cd β β')).mul (hu_cd ρ)
    let E_J : SpacetimePt4 → ℝ := fun p =>
      - ∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ ρ : Fin 4,
          ((∑ lam : Fin 4,
            pderivE4 lam (W_J α α' β β' ρ) p *
              maxwellStress4 g4 p (riemannCov4 g4 p α β) (riemannCov4 g4 p α' β') lam ρ) +
           W_J α α' β β' ρ p *
            (∑ lam : Fin 4,
              pderivE4 lam
                (fun q => maxwellStress4 g4 q (riemannCov4 g4 q α β) (riemannCov4 g4 q α' β') lam ρ) p))
    have hEJ_bd : BoundedByRiemannSqOn4 g4 K E_J := by
      refine boundedByRiemannSqOn4_neg
        (boundedByRiemannSqOn4_finset_sum Finset.univ fun α _ =>
          boundedByRiemannSqOn4_finset_sum Finset.univ fun α' _ =>
            boundedByRiemannSqOn4_finset_sum Finset.univ fun β _ =>
              boundedByRiemannSqOn4_finset_sum Finset.univ fun β' _ =>
                boundedByRiemannSqOn4_finset_sum Finset.univ fun ρ _ => ?_)
      exact boundedByRiemannSqOn4_add
        (boundedByRiemannSqOn4_finset_sum Finset.univ fun lam _ =>
          boundedByRiemannSqOn4_mul_cont hK
            ((contDiffOn_pderivE4 hU (n := 0) (hW_cd α α' β β' ρ) lam).continuousOn.mono hKU)
            (hMS_bd α β α' β' lam ρ))
        (boundedByRiemannSqOn4_mul_cont hK
          ((hW_cd α α' β β' ρ).continuousOn.mono hKU)
          (hdiv_MS_bd α β α' β' ρ))
    refine boundedByRiemannSqOn4_congr (fun p hpK => ?_) hEJ_bd
    have hp : p ∈ U := hKU hpK
    have hW_diff : ∀ α α' β β' ρ : Fin 4, DifferentiableAt ℝ (W_J α α' β β' ρ) p :=
      fun α α' β β' ρ => differentiableAt_of_contDiffOn hU le_rfl (hW_cd α α' β β' ρ) hp
    have hMS_diff : ∀ α β α' β' lam ρ : Fin 4,
        DifferentiableAt ℝ
          (fun q => maxwellStress4 g4 q (riemannCov4 g4 q α β) (riemannCov4 g4 q α' β') lam ρ) p :=
      fun α β α' β' lam ρ => differentiableAt_of_contDiffOn hU le_rfl (hMS_cd α β α' β' lam ρ) hp
    have hpderiv_J : ∀ lam : Fin 4,
        pderivE4 lam (fun q => belRobinsonCurrent4 g4 τ q lam) p =
        - ∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ ρ : Fin 4,
            (pderivE4 lam (W_J α α' β β' ρ) p *
              maxwellStress4 g4 p (riemannCov4 g4 p α β) (riemannCov4 g4 p α' β') lam ρ +
             W_J α α' β β' ρ p *
              pderivE4 lam
                (fun q => maxwellStress4 g4 q (riemannCov4 g4 q α β) (riemannCov4 g4 q α' β') lam ρ) p) := by
      intro lam
      have hfn : (fun q => belRobinsonCurrent4 g4 τ q lam) =
          fun q => (-1 : ℝ) * ∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ ρ : Fin 4,
            W_J α α' β β' ρ q *
              maxwellStress4 g4 q (riemannCov4 g4 q α β) (riemannCov4 g4 q α' β') lam ρ := by
        ext q; unfold belRobinsonCurrent4; dsimp [W_J]; ring
      rw [hfn, pderivE4_const_mul, neg_one_mul]
      congr 1
      rw [pderivE4_finset_sum Finset.univ fun α _ =>
        DifferentiableAt.fun_sum fun α' _ => DifferentiableAt.fun_sum fun β _ =>
          DifferentiableAt.fun_sum fun β' _ => DifferentiableAt.fun_sum fun ρ _ =>
            (hW_diff α α' β β' ρ).fun_mul (hMS_diff α β α' β' lam ρ)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [pderivE4_finset_sum Finset.univ fun α' _ =>
        DifferentiableAt.fun_sum fun β _ => DifferentiableAt.fun_sum fun β' _ =>
          DifferentiableAt.fun_sum fun ρ _ => (hW_diff α α' β β' ρ).fun_mul (hMS_diff α β α' β' lam ρ)]
      refine Finset.sum_congr rfl fun α' _ => ?_
      rw [pderivE4_finset_sum Finset.univ fun β _ =>
        DifferentiableAt.fun_sum fun β' _ => DifferentiableAt.fun_sum fun ρ _ =>
          (hW_diff α α' β β' ρ).fun_mul (hMS_diff α β α' β' lam ρ)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [pderivE4_finset_sum Finset.univ fun β' _ =>
        DifferentiableAt.fun_sum fun ρ _ => (hW_diff α α' β β' ρ).fun_mul (hMS_diff α β α' β' lam ρ)]
      refine Finset.sum_congr rfl fun β' _ => ?_
      rw [pderivE4_finset_sum Finset.univ fun ρ _ =>
        (hW_diff α α' β β' ρ).fun_mul (hMS_diff α β α' β' lam ρ)]
      exact Finset.sum_congr rfl fun ρ _ =>
        pderivE4_mul (hW_diff α α' β β' ρ) (hMS_diff α β α' β' lam ρ) lam
    obtain ⟨A_J, hAJ⟩ : ∃ A_J : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        A_J = fun lam α α' β β' ρ =>
          pderivE4 lam (W_J α α' β β' ρ) p *
            maxwellStress4 g4 p (riemannCov4 g4 p α β) (riemannCov4 g4 p α' β') lam ρ := ⟨_, rfl⟩
    obtain ⟨B_J, hBJ⟩ : ∃ B_J : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        B_J = fun lam α α' β β' ρ =>
          pderivE4 lam
            (fun q => maxwellStress4 g4 q (riemannCov4 g4 q α β) (riemannCov4 g4 q α' β') lam ρ) p := ⟨_, rfl⟩
    have hpderiv_AB : ∀ lam : Fin 4,
        pderivE4 lam (fun q => belRobinsonCurrent4 g4 τ q lam) p =
        - ∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ ρ : Fin 4,
            (A_J lam α α' β β' ρ + W_J α α' β β' ρ p * B_J lam α α' β β' ρ) := by
      intro lam
      rw [hpderiv_J lam, hAJ, hBJ]
    have hE_AB : E_J p =
        - ∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ ρ : Fin 4,
            ((∑ lam : Fin 4, A_J lam α α' β β' ρ) +
             W_J α α' β β' ρ p * (∑ lam : Fin 4, B_J lam α α' β β' ρ)) := by
      dsimp only [E_J]
      rw [hAJ, hBJ]
    rw [hE_AB]
    simp_rw [hpderiv_AB]
    rw [Finset.sum_neg_distrib]
    congr 1
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨c_coerc, hc_pos, hc_bd⟩ := hc_coerc_ex
  obtain ⟨C_div, hC_div_nn, hdiv_bd⟩ := hdiv_J_bd
  obtain ⟨C_J, hC_J_nn, hJ_bd⟩ := hJdτ_bd
  exact ⟨c_coerc, C_div, C_J, hc_pos, hC_div_nn, hC_J_nn,
    fun p hp => ⟨hc_bd p hp, hdiv_bd p hp, hJ_bd p hp⟩⟩

private lemma exists_lipschitz_on_closedBall4 {U : Set SpacetimePt4} (hU : IsOpen U)
    {p_c : SpacetimePt4} {R : ℝ} (hball_sub : Metric.closedBall p_c R ⊆ U)
    {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ∃ L_f : ℝ, 0 ≤ L_f ∧ ∀ x ∈ Metric.closedBall p_c R, ∀ y ∈ Metric.closedBall p_c R,
      |f y - f x| ≤ L_f * ‖y - x‖ := by
  let K : Set SpacetimePt4 := Metric.closedBall p_c R
  have hK : IsCompact K := isCompact_closedBall p_c R
  have hdf_cont : ContinuousOn (fun p => ∑ α : Fin 4, |pderivE4 α f p|) K :=
    continuousOn_finsetSum Finset.univ fun α _ =>
      ((contDiffOn_pderivE4 hU (n := 0) hf α).continuousOn.mono hball_sub).abs
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdf_cont
  let L_f : ℝ := max M 0
  refine ⟨L_f, le_max_right _ _, fun x hx y hy => ?_⟩
  have hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z :=
    fun z hz => differentiableAt_of_contDiffOn hU le_rfl hf (hball_sub hz)
  have hop : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ L_f := by
    intro z hz
    have hsum_le : ∑ α : Fin 4, |pderivE4 α f z| ≤ L_f := by
      have hnn : 0 ≤ ∑ α : Fin 4, |pderivE4 α f z| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h1 : ∑ α : Fin 4, |pderivE4 α f z| ≤ M := by
        have hm := hM z hz
        rwa [Real.norm_of_nonneg hnn] at hm
      exact le_trans h1 (le_max_left _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v => ?_
    have hv_eq : v = ∑ α : Fin 4, (v α) • basisE4 α := by
      ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
    have hLv : fderiv ℝ f z v = ∑ α : Fin 4, v α * pderivE4 α f z := by
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    rw [Real.norm_eq_abs, hLv]
    calc |∑ α : Fin 4, v α * pderivE4 α f z|
        ≤ ∑ α : Fin 4, |v α * pderivE4 α f z| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α : Fin 4, |v α| * |pderivE4 α f z| :=
          Finset.sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ ∑ α : Fin 4, ‖v‖ * |pderivE4 α f z| := by
          refine Finset.sum_le_sum fun α _ =>
            mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v α
      _ = (∑ α : Fin 4, |pderivE4 α f z|) * ‖v‖ := by rw [← Finset.mul_sum]; ring
      _ ≤ L_f * ‖v‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg v)
  simpa [Real.norm_eq_abs] using
    (convex_closedBall p_c R).norm_image_sub_le_of_norm_fderiv_le hdiff hop hx hy

/-- **Local Carleman-Weighted Bel–Robinson Cap Theorem**:
If `H` is `C¹` and future-causal decreasing (`-dH` future-causal) on the cap
`{q ∈ B_cl(p_c, 2 r_ball) | τ_base ≤ τ q ∧ 0 ≤ H q} ⊆ B(p_c, r_ball)`, and `R_cov` vanishes on a
`η_c`-neighborhood of `{H ≥ 0}` along the base slice `{τ = τ_base}`, then `riemann4 g4 = 0` at
every interior cap point `q_test ∈ B(p_c, r_ball)` with `τ_base < τ q_test` and `0 < H q_test`. -/
lemma riemann4_eq_zero_local_cap
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    {τ : SpacetimePt4 → ℝ}
    (hτ_cd : ContDiffOn ℝ 2 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {p_c : SpacetimePt4} {r_ball : ℝ} (hr_pos : 0 < r_ball)
    (hball_sub : Metric.closedBall p_c (2 * r_ball) ⊆ U)
    {τ_base : ℝ} {H : SpacetimePt4 → ℝ}
    (hH_cd : ContDiffOn ℝ 1 H U)
    (hH_sub : ∀ q ∈ Metric.closedBall p_c (2 * r_ball),
      τ_base ≤ τ q → 0 ≤ H q → q ∈ Metric.ball p_c r_ball)
    (hH_caus : ∀ q ∈ Metric.closedBall p_c (2 * r_ball),
      τ_base ≤ τ q → 0 ≤ H q →
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * pderivE4 α H q * pderivE4 β H q ≤ 0) ∧
        (0 ≤ ∑ α : Fin 4, observerU4 g4 τ q α * (- pderivE4 α H q)))
    (hR_base : ∃ η_c > 0, ∀ z ∈ Metric.closedBall p_c (2 * r_ball),
      τ z = τ_base → - η_c ≤ H z →
      ∀ α β μ ν : Fin 4, riemannCov4 g4 z α β μ ν = 0)
    {q_test : SpacetimePt4}
    (hq_ball : q_test ∈ Metric.ball p_c r_ball)
    (hq_tau : τ_base < τ q_test)
    (hq_H : 0 < H q_test) :
    ∀ α β μ ν : Fin 4, riemann4 g4 q_test α β μ ν = 0 := by
  have hlor := hvac.lorentzian
  let K_ball : Set SpacetimePt4 := Metric.closedBall p_c (2 * r_ball)
  have hK_cpt : IsCompact K_ball := isCompact_closedBall p_c (2 * r_ball)
  obtain ⟨hκ_cd, hT_cd, _, _, hRcov_cd, hJ_cd, hbounds⟩ :=
    contDiffOn_belRobinsonCurrent4_and_bounds hU hg4 hvac hτ_cd htimelike
  obtain ⟨c_coerc, C_div, C_J, hc_pos, hC_div_nn, hC_J_nn, hK_bd⟩ :=
    hbounds K_ball hK_cpt hball_sub
  obtain ⟨η_c, hη_pos, hR_zero_base⟩ := hR_base
  obtain ⟨B_st, hB_st_ge1, hB_st⟩ := exists_deriv_smoothTransition_bound
  let Λ : ℝ := (C_div + 1) / c_coerc
  have hΛ_pos : 0 < Λ := div_pos (by linarith) hc_pos
  let ψ_sp : SpacetimePt4 → ℝ := fun q =>
    Real.smoothTransition
      (((49 / 16 : ℝ) * r_ball ^ 2 - ‖q - p_c‖ ^ 2) / ((33 / 16 : ℝ) * r_ball ^ 2))
  have hψ_cd : ContDiff ℝ 1 ψ_sp := by
    have hns : ContDiff ℝ (⊤ : ℕ∞) (fun q : SpacetimePt4 => ‖q - p_c‖ ^ 2) :=
      contDiff_normSq4.comp (contDiff_id.sub contDiff_const)
    have htop : ContDiff ℝ (⊤ : ℕ∞) ψ_sp :=
      (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
        ((contDiff_const.sub hns).div_const _)
    exact htop.of_le (by simp)
  have hψ_nonneg : ∀ q, 0 ≤ ψ_sp q := fun _ => Real.smoothTransition.nonneg _
  have hψ_le1 : ∀ q, ψ_sp q ≤ 1 := fun _ => Real.smoothTransition.le_one _
  have hψ_one : ∀ q ∈ Metric.closedBall p_c r_ball, ψ_sp q = 1 := by
    intro q hq
    simp only [Metric.mem_closedBall, dist_eq_norm] at hq
    apply Real.smoothTransition.one_of_one_le
    have hsq : ‖q - p_c‖ ^ 2 ≤ r_ball ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    have hden_pos : 0 < (33 / 16 : ℝ) * r_ball ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]; linarith
  have hψ_zero : ∀ q : SpacetimePt4, (7 / 4 : ℝ) * r_ball ≤ ‖q - p_c‖ → ψ_sp q = 0 := by
    intro q hq
    apply Real.smoothTransition.zero_of_nonpos
    have hsq : ((7 / 4 : ℝ) * r_ball) ^ 2 ≤ ‖q - p_c‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq 2
    have hden_nn : 0 ≤ (33 / 16 : ℝ) * r_ball ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_nn
  let V_norm : SpacetimePt4 → SpacetimePt4 := fun q =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
      timeGradVec4 g4 τ q μ / (timeGradNorm4 g4 τ q) ^ 2
  have hV_dτ : ∀ q ∈ U, ∑ α : Fin 4, pderivE4 α τ q * V_norm q α = 1 := by
    intro q hq
    obtain ⟨hκq_pos, hudτ_q, _, _, _⟩ := observerU4_identities hlor htimelike hq
    have hκq_ne : timeGradNorm4 g4 τ q ≠ 0 := ne_of_gt hκq_pos
    have hv_eq : ∀ α : Fin 4, V_norm q α = observerU4 g4 τ q α / timeGradNorm4 g4 τ q := by
      intro α; dsimp [V_norm, observerU4]; field_simp [hκq_ne]
    simp_rw [hv_eq]
    have hsum :
        (∑ α : Fin 4, pderivE4 α τ q * (observerU4 g4 τ q α / timeGradNorm4 g4 τ q)) =
        (∑ α : Fin 4, observerU4 g4 τ q α * pderivE4 α τ q) / timeGradNorm4 g4 τ q := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsum, hudτ_q, div_self hκq_ne]
  have hV_cont : ContinuousOn V_norm K_ball := by
    have hpi : ContinuousOn (fun q : SpacetimePt4 => fun μ : Fin 4 =>
        timeGradVec4 g4 τ q μ / (timeGradNorm4 g4 τ q) ^ 2) U := by
      refine continuousOn_pi.mpr fun μ => (hT_cd μ).continuousOn.div (hκ_cd.continuousOn.pow 2) ?_
      intro q hq
      exact pow_ne_zero 2 (ne_of_gt (observerU4_identities hlor htimelike hq).1)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp_continuousOn hpi).mono hball_sub
  obtain ⟨M_V0, hM_V0⟩ := hK_cpt.exists_bound_of_continuousOn hV_cont
  let M_V : ℝ := max M_V0 1
  have hM_V_pos : 0 < M_V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hV_norm_le : ∀ q ∈ K_ball, ‖V_norm q‖ ≤ M_V :=
    fun q hq => le_trans (hM_V0 q hq) (le_max_left _ _)
  have hdτ_lip : ∃ L_dτ : ℝ, 0 ≤ L_dτ ∧
      ∀ α : Fin 4, ∀ x ∈ K_ball, ∀ y ∈ K_ball,
        |pderivE4 α τ y - pderivE4 α τ x| ≤ L_dτ * ‖y - x‖ := by
    choose Lf hLf_nn hLf using fun α : Fin 4 =>
      exists_lipschitz_on_closedBall4 hU hball_sub (contDiffOn_pderivE4 hU (n := 1) hτ_cd α)
    refine ⟨∑ α : Fin 4, Lf α, Finset.sum_nonneg fun α _ => hLf_nn α, fun α x hx y hy => ?_⟩
    have hle : Lf α ≤ ∑ β : Fin 4, Lf β :=
      Finset.single_le_sum (fun β _ => hLf_nn β) (Finset.mem_univ α)
    exact le_trans (hLf α x hx y hy) (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  obtain ⟨L_dτ, hL_dτ_nn, hL_dτ⟩ := hdτ_lip
  obtain ⟨L_H, hL_H_nn, hL_H⟩ := exists_lipschitz_on_closedBall4 hU hball_sub hH_cd
  have hR_lip : ∃ L_R : ℝ, 0 ≤ L_R ∧
      ∀ α β μ ν : Fin 4, ∀ x ∈ K_ball, ∀ y ∈ K_ball,
        |riemannCov4 g4 y α β μ ν - riemannCov4 g4 x α β μ ν| ≤ L_R * ‖y - x‖ := by
    choose Lr hLr_nn hLr using fun q : (Fin 4 × Fin 4 × Fin 4 × Fin 4) =>
      exists_lipschitz_on_closedBall4 hU hball_sub (hRcov_cd q.1 q.2.1 q.2.2.1 q.2.2.2)
    refine ⟨∑ q : (Fin 4 × Fin 4 × Fin 4 × Fin 4), Lr q,
      Finset.sum_nonneg fun q _ => hLr_nn q, fun α β μ ν x hx y hy => ?_⟩
    have hle : Lr (α, β, μ, ν) ≤ ∑ q : (Fin 4 × Fin 4 × Fin 4 × Fin 4), Lr q :=
      Finset.single_le_sum (fun q _ => hLr_nn q) (Finset.mem_univ (α, β, μ, ν))
    exact le_trans (hLr (α, β, μ, ν) x hx y hy) (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  obtain ⟨L_R, hL_R_nn, hL_R⟩ := hR_lip
  obtain ⟨M_H0, hM_H0⟩ := hK_cpt.exists_bound_of_continuousOn
    ((contDiff_one_maxZeroPow4.continuous.comp_continuousOn hH_cd.continuousOn).mono hball_sub)
  let M_WH : ℝ := max M_H0 1
  have hM_WH_nn : 0 ≤ M_WH := le_trans zero_le_one (le_max_right _ _)
  have hWH_le : ∀ q ∈ K_ball, maxZeroPow4 (H q) ≤ M_WH := fun q hq =>
    le_trans (le_abs_self _)
      (le_trans (by simpa [Real.norm_eq_abs] using hM_H0 q hq) (le_max_left _ _))
  let δ_step : ℝ :=
    min (r_ball / (2 * M_V))
      (min (1 / (16 * (L_dτ + 1) * M_V ^ 2))
           (η_c / (2 * (L_H + 1) * M_V)))
  have hδ_step_pos : 0 < δ_step := by
    dsimp [δ_step]
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hslab_R_bd : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_step →
      ∀ q ∈ K_ball, τ_base ≤ τ q → τ q ≤ τ_base + δ → 0 ≤ H q →
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (riemannCov4 g4 q α β μ ν) ^ 2) ≤
          (1024 * L_R ^ 2 * M_V ^ 2) * δ ^ 2 := by
    intro δ hδ_pos hδ_le q hqK hτ_lo hτ_hi hHq_nn
    have hq_in1 : q ∈ Metric.ball p_c r_ball := hH_sub q hqK hτ_lo hHq_nn
    have hq_norm : ‖q - p_c‖ < r_ball := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in1
    let γ : ℝ → SpacetimePt4 := fun s => q - s • V_norm q
    have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) (2 * δ), γ s ∈ K_ball := by
      intro s hs
      simp only [K_ball, Metric.mem_closedBall, dist_eq_norm]
      have h1 : 2 * δ * M_V ≤ r_ball := by
        have hle1 : δ ≤ r_ball / (2 * M_V) := le_trans hδ_le (min_le_left _ _)
        have := (le_div_iff₀ (by positivity : 0 < 2 * M_V)).mp hle1
        linarith
      calc ‖(q - s • V_norm q) - p_c‖
          = ‖(q - p_c) - s • V_norm q‖ := by congr 1; abel
        _ ≤ ‖q - p_c‖ + ‖s • V_norm q‖ := norm_sub_le _ _
        _ = ‖q - p_c‖ + s * ‖V_norm q‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ r_ball + (2 * δ) * M_V :=
            add_le_add (le_of_lt hq_norm)
              (mul_le_mul hs.2 (hV_norm_le q hqK) (norm_nonneg _) (by positivity))
        _ ≤ 2 * r_ball := by linarith
    let f_q : ℝ → ℝ := fun s => τ (γ s)
    have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (2 * δ),
        HasDerivAt f_q (- ∑ α : Fin 4, pderivE4 α τ (γ s) * V_norm q α) s := by
      intro s hs
      have hγs_U : γ s ∈ U := hball_sub (hγ_mem s hs)
      have hτ_diff : DifferentiableAt ℝ τ (γ s) :=
        differentiableAt_of_contDiffOn hU (by decide) hτ_cd hγs_U
      have hγ_d : HasDerivAt γ (- V_norm q) s := by
        simpa using ((hasDerivAt_id s).smul_const (V_norm q)).const_sub q
      have hc : HasDerivAt f_q (fderiv ℝ τ (γ s) (- V_norm q)) s :=
        hτ_diff.hasFDerivAt.comp_hasDerivAt s hγ_d
      refine hc.congr_deriv ?_
      have hv_sum : (- V_norm q) = ∑ α : Fin 4, (- V_norm q α) • basisE4 α := by
        ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
      rw [hv_sum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, smul_eq_mul]; unfold pderivE4; ring
    have hf_slope_le : ∀ s ∈ Set.Icc (0 : ℝ) (2 * δ),
        (- ∑ α : Fin 4, pderivE4 α τ (γ s) * V_norm q α) ≤ - (1 / 2 : ℝ) := by
      intro s hs
      have hdiff_sum :
          |(∑ α : Fin 4, pderivE4 α τ (γ s) * V_norm q α) -
           (∑ α : Fin 4, pderivE4 α τ q * V_norm q α)| ≤ 1 / 2 := by
        rw [← Finset.sum_sub_distrib]
        have hstep_norm : ‖γ s - q‖ ≤ 2 * δ * M_V := by
          dsimp [γ]
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
          exact mul_le_mul hs.2 (hV_norm_le q hqK) (norm_nonneg _) (by positivity)
        calc |∑ α : Fin 4, (pderivE4 α τ (γ s) * V_norm q α - pderivE4 α τ q * V_norm q α)|
            ≤ ∑ α : Fin 4, |(pderivE4 α τ (γ s) - pderivE4 α τ q) * V_norm q α| := by
              simpa [sub_mul] using Finset.abs_sum_le_sum_abs
                (fun α : Fin 4 => (pderivE4 α τ (γ s) - pderivE4 α τ q) * V_norm q α) Finset.univ
          _ = ∑ α : Fin 4, |pderivE4 α τ (γ s) - pderivE4 α τ q| * |V_norm q α| :=
              Finset.sum_congr rfl fun _ _ => abs_mul _ _
          _ ≤ ∑ _α : Fin 4, (L_dτ * (2 * δ * M_V)) * M_V := by
              refine Finset.sum_le_sum fun α _ => mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
              · exact le_trans (hL_dτ α q hqK (γ s) (hγ_mem s hs))
                  (mul_le_mul_of_nonneg_left hstep_norm hL_dτ_nn)
              · exact le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (V_norm q) α)
                  (hV_norm_le q hqK)
          _ = 8 * L_dτ * M_V ^ 2 * δ := by simp; ring
          _ ≤ 1 / 2 := by
              have hle2 : δ ≤ 1 / (16 * (L_dτ + 1) * M_V ^ 2) :=
                le_trans hδ_le (le_trans (min_le_right _ _) (min_le_left _ _))
              have hmul := (le_div_iff₀ (by positivity : 0 < 16 * (L_dτ + 1) * M_V ^ 2)).mp hle2
              nlinarith [sq_nonneg M_V, hδ_pos]
      have h1 := hV_dτ q (hball_sub hqK)
      rw [abs_le] at hdiff_sum
      linarith
    have hf_end : f_q (2 * δ) ≤ τ_base := by
      let g_q : ℝ → ℝ := fun s => f_q s + (1 / 2 : ℝ) * s
      have hd_lin : ∀ s : ℝ, HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t) (1 / 2 : ℝ) s :=
        fun s => ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).congr_deriv (mul_one _)
      have hg_cont : ContinuousOn g_q (Set.Icc 0 (2 * δ)) := by
        refine ContinuousOn.add ?_ (continuousOn_const.mul continuousOn_id)
        exact fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
      have hg_diff : DifferentiableOn ℝ g_q (interior (Set.Icc 0 (2 * δ))) :=
        fun s hs => (((hf_deriv s (interior_subset hs)).add (hd_lin s)).differentiableAt).differentiableWithinAt
      have hg_anti : AntitoneOn g_q (Set.Icc 0 (2 * δ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (2 * δ)) hg_cont hg_diff fun s hs => ?_
        have hgd : HasDerivAt g_q (- ∑ α : Fin 4, pderivE4 α τ (γ s) * V_norm q α + 1 / 2) s :=
          (hf_deriv s (interior_subset hs)).add (hd_lin s)
        rw [hgd.deriv]
        linarith [hf_slope_le s (interior_subset hs)]
      have hle := hg_anti (left_mem_Icc.mpr (by positivity))
        (right_mem_Icc.mpr (by positivity)) (by positivity)
      dsimp [g_q, f_q, γ] at hle
      simp only [zero_smul, sub_zero, mul_zero, add_zero] at hle
      linarith
    have hf_cont : ContinuousOn f_q (Set.Icc 0 (2 * δ)) :=
      fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
    have hτ_mem : τ_base ∈ Set.Icc (f_q (2 * δ)) (f_q 0) := by
      refine ⟨hf_end, ?_⟩
      dsimp [f_q, γ]; simp [hτ_lo]
    obtain ⟨s_star, hs_mem, hs_eq⟩ :=
      intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * δ) hf_cont hτ_mem
    let z : SpacetimePt4 := γ s_star
    have hzK : z ∈ K_ball := hγ_mem s_star hs_mem
    have hdist_qz : ‖q - z‖ ≤ 2 * M_V * δ := by
      dsimp [z, γ]
      rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hs_mem.1]
      calc s_star * ‖V_norm q‖ ≤ (2 * δ) * M_V :=
            mul_le_mul hs_mem.2 (hV_norm_le q hqK) (norm_nonneg _) (by positivity)
        _ = 2 * M_V * δ := by ring
    have hHz : - η_c ≤ H z := by
      have hdiffH := hL_H q hqK z hzK
      have hnorm_eq : ‖z - q‖ = ‖q - z‖ := norm_sub_rev z q
      rw [hnorm_eq] at hdiffH
      have h1 : |H z - H q| ≤ L_H * (2 * M_V * δ) :=
        le_trans hdiffH (mul_le_mul_of_nonneg_left hdist_qz hL_H_nn)
      have hle3 : δ ≤ η_c / (2 * (L_H + 1) * M_V) :=
        le_trans hδ_le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hmul3 := (le_div_iff₀ (by positivity : 0 < 2 * (L_H + 1) * M_V)).mp hle3
      rw [abs_le] at h1
      nlinarith [hδ_pos]
    have hRz0 := hR_zero_base z hzK hs_eq hHz
    have hR_each : ∀ α β μ ν : Fin 4,
        (riemannCov4 g4 q α β μ ν) ^ 2 ≤ (2 * L_R * M_V * δ) ^ 2 := by
      intro α β μ ν
      have hd := hL_R α β μ ν z hzK q hqK
      rw [hRz0 α β μ ν, sub_zero] at hd
      have hb : |riemannCov4 g4 q α β μ ν| ≤ 2 * L_R * M_V * δ := by
        calc |riemannCov4 g4 q α β μ ν| ≤ L_R * ‖q - z‖ := hd
          _ ≤ L_R * (2 * M_V * δ) := mul_le_mul_of_nonneg_left hdist_qz hL_R_nn
          _ = 2 * L_R * M_V * δ := by ring
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rwa [sq_abs] at hsq
    calc ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (riemannCov4 g4 q α β μ ν) ^ 2
        ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, ∑ _μ : Fin 4, ∑ _ν : Fin 4, (2 * L_R * M_V * δ) ^ 2 :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
            Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hR_each α β μ ν
      _ = (1024 * L_R ^ 2 * M_V ^ 2) * δ ^ 2 := by simp; ring
  let Φ_carleman : SpacetimePt4 → ℝ := fun q =>
    Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) *
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (riemannCov4 g4 q α β μ ν) ^ 2)
  let C_slab : ℝ :=
    B_st * M_WH * C_J * (1024 * L_R ^ 2 * M_V ^ 2) * (volume K_ball).toReal
  have hC_slab_nn : 0 ≤ C_slab := by
    dsimp [C_slab]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one hB_st_ge1) hM_WH_nn) hC_J_nn)
        (by positivity))
      ENNReal.toReal_nonneg
  have hcarleman_int : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_step →
      let χ_δ : ℝ → ℝ := fun s => Real.smoothTransition (s / δ)
      let Ψ_δ : SpacetimePt4 → ℝ :=
        (Metric.ball p_c (2 * r_ball)).indicator
          (fun q => ψ_sp q * χ_δ (τ q - τ_base) * Φ_carleman q)
      Integrable Ψ_δ volume ∧ (∫ q : SpacetimePt4, Ψ_δ q) ≤ C_slab * δ := by
    intro δ hδ_pos hδ_le χ_δ Ψ_δ
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    have hχ_cd : ContDiff ℝ 1 χ_δ :=
      ((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
        (contDiff_id.div_const δ)).of_le (by simp)
    let W_core : SpacetimePt4 → ℝ := fun q =>
      χ_δ (τ q - τ_base) * Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q)
    have hτ1 : ContDiffOn ℝ 1 τ U := hτ_cd.of_le (by decide)
    have hW_cd : ContDiffOn ℝ 1 W_core U :=
      ((hχ_cd.comp_contDiffOn (hτ1.sub contDiffOn_const)).mul
        ((contDiffOn_const.mul (hτ1.sub contDiffOn_const)).exp)).mul
        (contDiff_one_maxZeroPow4.comp_contDiffOn hH_cd)
    let F_vec : Fin 4 → SpacetimePt4 → ℝ := fun lam q =>
      W_core q * belRobinsonCurrent4 g4 τ q lam
    have hF_ext := fun lam : Fin 4 =>
      contDiff_one_zero_ext_ball4 hU hr_pos hball_sub hψ_cd hψ_zero (hW_cd.mul (hJ_cd lam))
    let V_vec : Fin 4 → SpacetimePt4 → ℝ := fun lam =>
      (Metric.ball p_c (2 * r_ball)).indicator (fun q => ψ_sp q * F_vec lam q)
    have hsum_int_zero : (∫ q : SpacetimePt4, ∑ lam : Fin 4, pderivE4 lam (V_vec lam) q) = 0 := by
      rw [integral_finsetSum Finset.univ fun lam _ =>
        ((contDiff_pderivE4 (hF_ext lam).1 lam).continuous).integrable_of_hasCompactSupport
          (by
            refine HasCompactSupport.intro (hF_ext lam).2.1.isCompact fun q hq => ?_
            have hz : V_vec lam =ᶠ[nhds q] 0 := by
              rw [Filter.EventuallyEq, eventually_nhds_iff]
              exact ⟨(tsupport (V_vec lam))ᶜ, fun z hz => image_eq_zero_of_notMem_tsupport hz,
                isOpen_compl_iff.mpr (hF_ext lam).2.1.isClosed, hq⟩
            dsimp only [pderivE4]; rw [hz.fderiv_eq]; simp)]
      simp [fun lam => integral_pderivE4_eq_zero_of_hasCompactSupport lam (hF_ext lam).1 (hF_ext lam).2.1]
    have hΨ_cont_cpt : Continuous Ψ_δ ∧ HasCompactSupport Ψ_δ := by
      have hΦ_cd : ContDiffOn ℝ 1 Φ_carleman U :=
        (((contDiffOn_const.mul (hτ1.sub contDiffOn_const)).exp).mul
          (contDiff_one_maxZeroPow4.comp_contDiffOn hH_cd)).mul
          (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
            ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => (hRcov_cd α β μ ν).pow 2)
      have h1 := contDiff_one_zero_ext_ball4 hU hr_pos hball_sub hψ_cd hψ_zero
        ((hχ_cd.comp_contDiffOn (hτ1.sub (contDiffOn_const (c := τ_base)))).mul hΦ_cd)
      have heq : Ψ_δ = (Metric.ball p_c (2 * r_ball)).indicator
          (fun q => ψ_sp q * (χ_δ (τ q - τ_base) * Φ_carleman q)) := by
        ext q
        by_cases hqb : q ∈ Metric.ball p_c (2 * r_ball)
        · dsimp only [Ψ_δ]; rw [Set.indicator_of_mem hqb, Set.indicator_of_mem hqb]; ring
        · dsimp only [Ψ_δ]; rw [Set.indicator_of_notMem hqb, Set.indicator_of_notMem hqb]
      rw [heq]
      exact ⟨h1.1.continuous, h1.2.1⟩
    have hΨ_int : Integrable Ψ_δ volume :=
      hΨ_cont_cpt.1.integrable_of_hasCompactSupport hΨ_cont_cpt.2
    let B_const : ℝ :=
      B_st * M_WH * C_J * (1024 * L_R ^ 2 * M_V ^ 2) * δ
    let Dom_fn : SpacetimePt4 → ℝ := K_ball.indicator (fun _ => B_const)
    have hDom_int : Integrable Dom_fn volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hpw_le : ∀ q : SpacetimePt4,
        Ψ_δ q + (∑ lam : Fin 4, pderivE4 lam (V_vec lam) q) ≤ Dom_fn q := by
      intro q
      by_cases hqb : q ∈ Metric.ball p_c (2 * r_ball)
      · have hqK : q ∈ K_ball := Metric.ball_subset_closedBall hqb
        have hqU : q ∈ U := hball_sub hqK
        dsimp only [Dom_fn, Ψ_δ]
        rw [Set.indicator_of_mem hqK, Set.indicator_of_mem hqb]
        have hp_in : ∀ lam : Fin 4,
            pderivE4 lam (V_vec lam) q = pderivE4 lam (fun z => ψ_sp z * F_vec lam z) q :=
          fun lam => (hF_ext lam).2.2 lam q hqb
        simp_rw [hp_in]
        have hψ_d : DifferentiableAt ℝ ψ_sp q := hψ_cd.differentiable one_ne_zero q
        have hW_d : DifferentiableAt ℝ W_core q :=
          differentiableAt_of_contDiffOn hU le_rfl hW_cd hqU
        have hJ_d : ∀ lam : Fin 4, DifferentiableAt ℝ (fun z => belRobinsonCurrent4 g4 τ z lam) q :=
          fun lam => differentiableAt_of_contDiffOn hU le_rfl (hJ_cd lam) hqU
        have hτ_d : DifferentiableAt ℝ τ q :=
          differentiableAt_of_contDiffOn hU le_rfl hτ1 hqU
        have hH_d : DifferentiableAt ℝ H q :=
          differentiableAt_of_contDiffOn hU le_rfl hH_cd hqU
        have hψ_W_zero : ∀ lam : Fin 4, pderivE4 lam ψ_sp q * W_core q = 0 := by
          intro lam
          by_cases hτq : τ q < τ_base
          · have hχ0 : χ_δ (τ q - τ_base) = 0 :=
              Real.smoothTransition.zero_of_nonpos
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ_pos))
            dsimp [W_core]; rw [hχ0]; ring
          · have hτ_ge : τ_base ≤ τ q := le_of_not_gt hτq
            by_cases hHq : 0 ≤ H q
            · have hq_in1 : q ∈ Metric.ball p_c r_ball := hH_sub q hqK hτ_ge hHq
              have hev1 : ψ_sp =ᶠ[nhds q] fun _ => (1 : ℝ) := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hq_in1] with z hz
                exact hψ_one z (Metric.ball_subset_closedBall hz)
              have hd0 : pderivE4 lam ψ_sp q = 0 := by simp [pderivE4, hev1.fderiv_eq]
              rw [hd0, zero_mul]
            · have hH_lt : H q < 0 := lt_of_not_ge hHq
              have hWH0 : maxZeroPow4 (H q) = 0 := by
                dsimp [maxZeroPow4]; rw [max_eq_left (le_of_lt hH_lt)]; ring
              dsimp [W_core]; rw [hWH0]; ring
        have hχ_deriv : ∀ s : ℝ,
            HasDerivAt χ_δ (deriv Real.smoothTransition (s / δ) / δ) s := by
          intro s
          have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (s / δ)) (s / δ) :=
            ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
          have h2 : HasDerivAt (fun t : ℝ => t / δ) (1 / δ) s :=
            (hasDerivAt_id s).div_const δ
          have h3 : deriv Real.smoothTransition (s / δ) * (1 / δ) =
              deriv Real.smoothTransition (s / δ) / δ := by ring
          exact (h1.comp s h2).congr_deriv h3
        have hexp_deriv : ∀ s : ℝ,
            HasDerivAt (fun t : ℝ => Real.exp (- Λ * t)) (- Λ * Real.exp (- Λ * s)) s := by
          intro s
          have h1 : HasDerivAt (fun t : ℝ => - Λ * t) (- Λ) s :=
            ((hasDerivAt_id s).const_mul (- Λ)).congr_deriv (mul_one _)
          have h2 : Real.exp (- Λ * s) * (- Λ) = - Λ * Real.exp (- Λ * s) := by ring
          exact ((Real.hasDerivAt_exp (- Λ * s)).comp s h1).congr_deriv h2
        have hpderiv_W : ∀ lam : Fin 4,
            pderivE4 lam W_core q =
              ((deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
                Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) -
               Λ * W_core q) * pderivE4 lam τ q +
              χ_δ (τ q - τ_base) * Real.exp (- Λ * (τ q - τ_base)) *
                (4 * (max (0 : ℝ) (H q)) ^ 3) * pderivE4 lam H q := by
          intro lam
          have hsub_d : DifferentiableAt ℝ (fun z => τ z - τ_base) q :=
            hτ_d.fun_sub (differentiableAt_const τ_base)
          have hsub_p : pderivE4 lam (fun z => τ z - τ_base) q = pderivE4 lam τ q := by
            rw [pderivE4_sub hτ_d (differentiableAt_const τ_base)]
            have hc0 : pderivE4 lam (fun _ => τ_base) q = 0 := by simp [pderivE4, fderiv_const_apply]
            rw [hc0, sub_zero]
          have hd_χ : DifferentiableAt ℝ (fun z => χ_δ (τ z - τ_base)) q :=
            (hχ_cd.differentiable one_ne_zero _).comp q hsub_d
          have hd_e : DifferentiableAt ℝ (fun z => Real.exp (- Λ * (τ z - τ_base))) q :=
            (hsub_d.const_mul (- Λ)).exp
          have hd_m : DifferentiableAt ℝ (fun z => maxZeroPow4 (H z)) q :=
            (contDiff_one_maxZeroPow4.differentiable one_ne_zero _).comp q hH_d
          dsimp [W_core]
          rw [pderivE4_mul (hd_χ.fun_mul hd_e) hd_m,
            pderivE4_mul hd_χ hd_e,
            pderivE4_comp_1d (hχ_deriv (τ q - τ_base)) hsub_d lam,
            pderivE4_comp_1d (hexp_deriv (τ q - τ_base)) hsub_d lam,
            pderivE4_comp_1d (hasDerivAt_maxZeroPow4 (H q)) hH_d lam,
            hsub_p]
          ring
        have hdiv_expand :
            (∑ lam : Fin 4, pderivE4 lam (fun z => ψ_sp z * F_vec lam z) q) =
            ψ_sp q *
              (((deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
                  Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) -
                Λ * W_core q) *
                (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q) -
               4 * χ_δ (τ q - τ_base) * Real.exp (- Λ * (τ q - τ_base)) *
                (max (0 : ℝ) (H q)) ^ 3 *
                (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * (- pderivE4 lam H q)) +
               W_core q * (∑ lam : Fin 4, pderivE4 lam (fun z => belRobinsonCurrent4 g4 τ z lam) q)) := by
          have hterm : ∀ lam : Fin 4,
              pderivE4 lam (fun z => ψ_sp z * F_vec lam z) q =
              ψ_sp q * (pderivE4 lam W_core q * belRobinsonCurrent4 g4 τ q lam +
                W_core q * pderivE4 lam (fun z => belRobinsonCurrent4 g4 τ z lam) q) := by
            intro lam
            dsimp [F_vec]
            rw [pderivE4_mul hψ_d (hW_d.fun_mul (hJ_d lam)),
              pderivE4_mul hW_d (hJ_d lam)]
            have hz0 := hψ_W_zero lam
            linear_combination belRobinsonCurrent4 g4 τ q lam * hz0
          simp_rw [hterm, ← Finset.mul_sum, hpderiv_W]
          congr 1
          simp only [Fin.sum_univ_four]
          ring
        rw [hdiv_expand]
        obtain ⟨hcoerc_q, hdiv_q, hJ_q⟩ := hK_bd q hqK
        let R_sq : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (riemannCov4 g4 q α β μ ν) ^ 2
        have hW_nn : 0 ≤ W_core q :=
          mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (le_of_lt (Real.exp_pos _)))
            (pow_nonneg (le_max_left 0 (H q)) 4)
        have hH_term_nn :
            0 ≤ 4 * χ_δ (τ q - τ_base) * Real.exp (- Λ * (τ q - τ_base)) *
              (max (0 : ℝ) (H q)) ^ 3 *
              (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * (- pderivE4 lam H q)) := by
          by_cases hτq : τ q < τ_base
          · have hχ0 : χ_δ (τ q - τ_base) = 0 :=
              Real.smoothTransition.zero_of_nonpos
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ_pos))
            rw [hχ0]; simp
          · by_cases hHq : 0 ≤ H q
            · obtain ⟨hc1, hc2⟩ := hH_caus q hqK (le_of_not_gt hτq) hHq
              have hc1' : ∑ α : Fin 4, ∑ β : Fin 4,
                  (g4 q)⁻¹ α β * (- pderivE4 α H q) * (- pderivE4 β H q) ≤ 0 := by
                have heq : (∑ α : Fin 4, ∑ β : Fin 4,
                    (g4 q)⁻¹ α β * (- pderivE4 α H q) * (- pderivE4 β H q)) =
                    ∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * pderivE4 α H q * pderivE4 β H q :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                rwa [heq]
              have hJ_H_nn :=
                (belRobinsonCurrent4_positivity_and_coercivity hlor htimelike hqU).1
                  (fun α => - pderivE4 α H q) hc1' hc2
              exact mul_nonneg
                (mul_nonneg
                  (mul_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))
                    (le_of_lt (Real.exp_pos _)))
                  (pow_nonneg (le_max_left 0 (H q)) 3))
                hJ_H_nn
            · have h0 : max (0 : ℝ) (H q) = 0 := max_eq_left (le_of_lt (lt_of_not_ge hHq))
              rw [h0]; simp
        have hcarleman_le :
            χ_δ (τ q - τ_base) * Φ_carleman q -
              Λ * W_core q * (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q) +
              W_core q * (∑ lam : Fin 4, pderivE4 lam (fun z => belRobinsonCurrent4 g4 τ z lam) q) ≤ 0 := by
          have h1 : χ_δ (τ q - τ_base) * Φ_carleman q = W_core q * R_sq := by
            dsimp [W_core, Φ_carleman, R_sq]; ring
          have h2 : W_core q * (∑ lam : Fin 4, pderivE4 lam (fun z => belRobinsonCurrent4 g4 τ z lam) q) ≤
              W_core q * (C_div * R_sq) :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hdiv_q) hW_nn
          have h3 : W_core q * (Λ * (c_coerc * R_sq)) ≤
              Λ * W_core q * (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q) := by
            have := mul_le_mul_of_nonneg_left hcoerc_q (mul_nonneg (le_of_lt hΛ_pos) hW_nn)
            linarith
          have hΛc : Λ * (c_coerc * R_sq) = (C_div + 1) * R_sq := by
            dsimp [Λ]; field_simp [ne_of_gt hc_pos]
          rw [hΛc] at h3
          linarith
        have hslab_le :
            (deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
              Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) *
              (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q) ≤ B_const := by
          by_cases hτ_lo : τ_base ≤ τ q
          · by_cases hτ_hi : τ q ≤ τ_base + δ
            · by_cases hHq : 0 ≤ H q
              · have hR_δ := hslab_R_bd hδ_pos hδ_le q hqK hτ_lo hτ_hi hHq
                have hexp_le1 : Real.exp (- Λ * (τ q - τ_base)) ≤ 1 := by
                  rw [Real.exp_le_one_iff]
                  nlinarith [hΛ_pos]
                have hst_nn := (hB_st ((τ q - τ_base) / δ)).1
                have hst_le := (hB_st ((τ q - τ_base) / δ)).2
                have hJ_le_δ :
                    |∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q| ≤
                      C_J * ((1024 * L_R ^ 2 * M_V ^ 2) * δ ^ 2) :=
                  le_trans hJ_q (mul_le_mul_of_nonneg_left hR_δ hC_J_nn)
                calc (deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
                      Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) *
                      (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q)
                    ≤ (B_st / δ) * 1 * M_WH *
                        |∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q| := by
                      have hfac1 :
                          (deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
                            Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) ≤
                          (B_st / δ) * 1 * M_WH := by
                        refine mul_le_mul
                          (mul_le_mul (div_le_div_of_nonneg_right hst_le (le_of_lt hδ_pos))
                            hexp_le1 (le_of_lt (Real.exp_pos _))
                            (div_nonneg (le_trans zero_le_one hB_st_ge1) (le_of_lt hδ_pos)))
                          (hWH_le q hqK) (pow_nonneg (le_max_left 0 (H q)) 4)
                          (by positivity)
                      have hlhs_le_abs :
                          (deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
                            Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) *
                            (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q) ≤
                          (deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
                            Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) *
                            |∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q| :=
                        mul_le_mul_of_nonneg_left (le_abs_self _)
                          (mul_nonneg (mul_nonneg (div_nonneg hst_nn (le_of_lt hδ_pos))
                            (le_of_lt (Real.exp_pos _)))
                            (pow_nonneg (le_max_left 0 (H q)) 4))
                      exact le_trans hlhs_le_abs
                        (mul_le_mul_of_nonneg_right hfac1 (abs_nonneg _))
                  _ ≤ (B_st / δ) * 1 * M_WH * (C_J * ((1024 * L_R ^ 2 * M_V ^ 2) * δ ^ 2)) :=
                      mul_le_mul_of_nonneg_left hJ_le_δ (by positivity)
                  _ = B_const := by dsimp [B_const]; field_simp [hδ_ne]
              · have hWH0 : maxZeroPow4 (H q) = 0 := by
                  dsimp [maxZeroPow4]; rw [max_eq_left (le_of_lt (lt_of_not_ge hHq))]; ring
                rw [hWH0]; simp only [mul_zero, zero_mul]
                dsimp [B_const]; positivity
            · have hgt1 : 1 < (τ q - τ_base) / δ := by
                rw [one_lt_div hδ_pos]; linarith
              have hd0 : deriv Real.smoothTransition ((τ q - τ_base) / δ) = 0 := by
                have hev : Real.smoothTransition =ᶠ[nhds ((τ q - τ_base) / δ)] fun _ => (1 : ℝ) := by
                  filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hgt1] with y hy
                  exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
                rw [hev.deriv_eq, deriv_const]
              rw [hd0]; simp only [zero_div, zero_mul]
              dsimp [B_const]; positivity
          · have hlt0 : (τ q - τ_base) / δ < 0 :=
              div_neg_of_neg_of_pos (by linarith) hδ_pos
            have hd0 : deriv Real.smoothTransition ((τ q - τ_base) / δ) = 0 := by
              have hev : Real.smoothTransition =ᶠ[nhds ((τ q - τ_base) / δ)] fun _ => (0 : ℝ) := by
                filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hlt0] with y hy
                exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
              rw [hev.deriv_eq, deriv_const]
            rw [hd0]; simp only [zero_div, zero_mul]
            dsimp [B_const]; positivity
        have htot_in :
            ψ_sp q * χ_δ (τ q - τ_base) * Φ_carleman q +
              ψ_sp q *
                (((deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
                    Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) -
                  Λ * W_core q) *
                  (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q) -
                 4 * χ_δ (τ q - τ_base) * Real.exp (- Λ * (τ q - τ_base)) *
                  (max (0 : ℝ) (H q)) ^ 3 *
                  (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * (- pderivE4 lam H q)) +
                 W_core q * (∑ lam : Fin 4, pderivE4 lam (fun z => belRobinsonCurrent4 g4 τ z lam) q)) ≤
            ψ_sp q * B_const := by
          have h1 :
              ψ_sp q * χ_δ (τ q - τ_base) * Φ_carleman q +
                ψ_sp q *
                  (((deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
                      Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) -
                    Λ * W_core q) *
                    (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q) -
                   4 * χ_δ (τ q - τ_base) * Real.exp (- Λ * (τ q - τ_base)) *
                    (max (0 : ℝ) (H q)) ^ 3 *
                    (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * (- pderivE4 lam H q)) +
                   W_core q * (∑ lam : Fin 4, pderivE4 lam (fun z => belRobinsonCurrent4 g4 τ z lam) q)) =
              ψ_sp q *
                ((χ_δ (τ q - τ_base) * Φ_carleman q -
                   Λ * W_core q * (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q) +
                   W_core q * (∑ lam : Fin 4, pderivE4 lam (fun z => belRobinsonCurrent4 g4 τ z lam) q)) -
                 (4 * χ_δ (τ q - τ_base) * Real.exp (- Λ * (τ q - τ_base)) *
                   (max (0 : ℝ) (H q)) ^ 3 *
                   (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * (- pderivE4 lam H q))) +
                 ((deriv Real.smoothTransition ((τ q - τ_base) / δ) / δ) *
                   Real.exp (- Λ * (τ q - τ_base)) * maxZeroPow4 (H q) *
                   (∑ lam : Fin 4, belRobinsonCurrent4 g4 τ q lam * pderivE4 lam τ q))) := by
            ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left (by linarith) (hψ_nonneg q)
        have hB_nn : 0 ≤ B_const := by dsimp [B_const]; positivity
        calc _ ≤ ψ_sp q * B_const := htot_in
          _ ≤ 1 * B_const := mul_le_mul_of_nonneg_right (hψ_le1 q) hB_nn
          _ = B_const := one_mul _
      · have hΨ0 : Ψ_δ q = 0 := Set.indicator_of_notMem hqb _
        have hdV0 : ∀ lam : Fin 4, pderivE4 lam (V_vec lam) q = 0 := by
          intro lam
          simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hqb
          have hgt : (7 / 4 : ℝ) * r_ball < ‖q - p_c‖ := by linarith
          have hopen : IsOpen {z : SpacetimePt4 | (7 / 4 : ℝ) * r_ball < ‖z - p_c‖} :=
            isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
          have hev0 : V_vec lam =ᶠ[nhds q] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hgt] with z hz
            by_cases hzb : z ∈ Metric.ball p_c (2 * r_ball)
            · dsimp only [V_vec]
              rw [Set.indicator_of_mem hzb, hψ_zero z (le_of_lt hz), zero_mul]
            · exact Set.indicator_of_notMem hzb _
          dsimp only [pderivE4]; rw [hev0.fderiv_eq]; simp
        rw [hΨ0]
        simp only [hdV0, Finset.sum_const_zero, add_zero]
        dsimp only [Dom_fn]
        by_cases hqK : q ∈ K_ball
        · rw [Set.indicator_of_mem hqK]; dsimp [B_const]; positivity
        · rw [Set.indicator_of_notMem hqK]
    have hsum_V_int : Integrable (fun q => ∑ lam : Fin 4, pderivE4 lam (V_vec lam) q) volume := by
      refine integrable_finsetSum Finset.univ fun lam _ => ?_
      refine ((contDiff_pderivE4 (hF_ext lam).1 lam).continuous).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (hF_ext lam).2.1.isCompact fun q hq => ?_
      have hz : V_vec lam =ᶠ[nhds q] 0 := by
        rw [Filter.EventuallyEq, eventually_nhds_iff]
        exact ⟨(tsupport (V_vec lam))ᶜ, fun z hz => image_eq_zero_of_notMem_tsupport hz,
          isOpen_compl_iff.mpr (hF_ext lam).2.1.isClosed, hq⟩
      dsimp only [pderivE4]; rw [hz.fderiv_eq]; simp
    have hint_le :
        (∫ q : SpacetimePt4, (Ψ_δ q + ∑ lam : Fin 4, pderivE4 lam (V_vec lam) q)) ≤
          ∫ q : SpacetimePt4, Dom_fn q :=
      integral_mono (hΨ_int.add hsum_V_int) hDom_int hpw_le
    rw [integral_add hΨ_int hsum_V_int, hsum_int_zero, add_zero] at hint_le
    have hDom_val : (∫ q : SpacetimePt4, Dom_fn q) = C_slab * δ := by
      dsimp [Dom_fn]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
      change (volume K_ball).toReal * B_const = C_slab * δ
      dsimp [B_const, C_slab]
      ring
    rw [hDom_val] at hint_le
    exact ⟨hΨ_int, hint_le⟩
  have hRcov_q0 : ∀ α β μ ν : Fin 4, riemannCov4 g4 q_test α β μ ν = 0 := by
    intro α₀ β₀ μ₀ ν₀
    by_contra hne0
    have hqU : q_test ∈ U :=
      hball_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hq_ball))
    have hsq_pos : 0 < ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (riemannCov4 g4 q_test α β μ ν) ^ 2 := by
      have h0 : 0 < (riemannCov4 g4 q_test α₀ β₀ μ₀ ν₀) ^ 2 := sq_pos_of_ne_zero hne0
      have h4 := Finset.single_le_sum (f := fun ν : Fin 4 => (riemannCov4 g4 q_test α₀ β₀ μ₀ ν) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ ν₀)
      have h3 := Finset.single_le_sum
        (f := fun μ : Fin 4 => ∑ ν : Fin 4, (riemannCov4 g4 q_test α₀ β₀ μ ν) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ μ₀)
      have h2 := Finset.single_le_sum
        (f := fun β : Fin 4 => ∑ μ : Fin 4, ∑ ν : Fin 4, (riemannCov4 g4 q_test α₀ β μ ν) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ β₀)
      have h1 := Finset.single_le_sum
        (f := fun α : Fin 4 => ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (riemannCov4 g4 q_test α β μ ν) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ α₀)
      exact lt_of_lt_of_le h0 (le_trans h4 (le_trans h3 (le_trans h2 h1)))
    let c₀ : ℝ := Φ_carleman q_test
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀, Φ_carleman, maxZeroPow4]
      rw [max_eq_right (le_of_lt hq_H)]
      exact mul_pos (mul_pos (Real.exp_pos _) (pow_pos hq_H 4)) hsq_pos
    have hΦ_contAt : ContinuousAt Φ_carleman q_test := by
      have hΦ_contU : ContinuousOn Φ_carleman U :=
        (((continuousOn_const.mul (hτ_cd.continuousOn.sub continuousOn_const)).rexp).mul
          (contDiff_one_maxZeroPow4.continuous.comp_continuousOn hH_cd.continuousOn)).mul
          (continuousOn_finsetSum Finset.univ fun α _ =>
            continuousOn_finsetSum Finset.univ fun β _ =>
              continuousOn_finsetSum Finset.univ fun μ _ =>
                continuousOn_finsetSum Finset.univ fun ν _ =>
                  (hRcov_cd α β μ ν).continuousOn.pow 2)
      exact hΦ_contU.continuousAt (hU.mem_nhds hqU)
    have hτ_contAt : ContinuousAt τ q_test := hτ_cd.continuousOn.continuousAt (hU.mem_nhds hqU)
    let δ₁ : ℝ := (τ q_test - τ_base) / 2
    have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
    have hev_nbhd : ∀ᶠ q in nhds q_test,
        q ∈ Metric.ball p_c r_ball ∧ τ_base + δ₁ < τ q ∧ c₀ / 2 < Φ_carleman q := by
      have h1 : ∀ᶠ q in nhds q_test, q ∈ Metric.ball p_c r_ball :=
        Metric.isOpen_ball.mem_nhds hq_ball
      have h2 : ∀ᶠ q in nhds q_test, τ_base + δ₁ < τ q :=
        hτ_contAt.eventually ((isOpen_lt' (τ_base + δ₁)).mem_nhds (by dsimp [δ₁]; linarith))
      have h3 : ∀ᶠ q in nhds q_test, c₀ / 2 < Φ_carleman q :=
        hΦ_contAt.eventually ((isOpen_lt' (c₀ / 2)).mem_nhds (half_lt_self hc₀_pos))
      filter_upwards [h1, h2, h3] with q hq1 hq2 hq3 using ⟨hq1, hq2, hq3⟩
    rw [Metric.eventually_nhds_iff_ball] at hev_nbhd
    obtain ⟨ρ_test, hρ_pos, hρ_prop⟩ := hev_nbhd
    let B_small : Set SpacetimePt4 := Metric.ball q_test ρ_test
    have hvol_pos : 0 < (volume B_small).toReal :=
      ENNReal.toReal_pos
        (ne_of_gt (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hρ_pos)))
        measure_ball_lt_top.ne
    let I₀ : ℝ := (c₀ / 2) * (volume B_small).toReal
    have hI₀_pos : 0 < I₀ := mul_pos (half_pos hc₀_pos) hvol_pos
    let δ : ℝ := min δ_step (min (δ₁ / 2) (I₀ / (2 * (C_slab + 1))))
    have hδ_pos : 0 < δ :=
      lt_min hδ_step_pos (lt_min (half_pos hδ₁_pos) (div_pos hI₀_pos (by linarith)))
    have hδ_le_step : δ ≤ δ_step := min_le_left _ _
    have hδ_lt_δ₁ : δ < δ₁ :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₁_pos)
    obtain ⟨hΨ_int, hΨ_le⟩ := hcarleman_int hδ_pos hδ_le_step
    let χ_δ : ℝ → ℝ := fun s => Real.smoothTransition (s / δ)
    let Ψ_δ : SpacetimePt4 → ℝ :=
      (Metric.ball p_c (2 * r_ball)).indicator
        (fun q => ψ_sp q * χ_δ (τ q - τ_base) * Φ_carleman q)
    have hΨ_nn : ∀ q : SpacetimePt4, 0 ≤ Ψ_δ q := by
      intro q
      dsimp only [Ψ_δ]
      by_cases hqb : q ∈ Metric.ball p_c (2 * r_ball)
      · rw [Set.indicator_of_mem hqb]
        exact mul_nonneg (mul_nonneg (hψ_nonneg q) (Real.smoothTransition.nonneg _))
          (mul_nonneg
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_max_left 0 (H q)) 4))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      · rw [Set.indicator_of_notMem hqb]
    have hI₀_le_set : I₀ ≤ ∫ q in B_small, Ψ_δ q := by
      have hc : (∫ _q in B_small, (c₀ / 2 : ℝ)) = I₀ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      rw [← hc]
      refine setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne))
        hΨ_int.integrableOn measurableSet_ball fun q hq => ?_
      obtain ⟨hq_b1, hq_τ1, hq_Φ1⟩ := hρ_prop q hq
      have hq_b2 : q ∈ Metric.ball p_c (2 * r_ball) :=
        Metric.ball_subset_ball (by linarith) hq_b1
      dsimp only [Ψ_δ]
      rw [Set.indicator_of_mem hq_b2, hψ_one q (Metric.ball_subset_closedBall hq_b1)]
      have hχ1 : χ_δ (τ q - τ_base) = 1 :=
        Real.smoothTransition.one_of_one_le
          ((one_le_div hδ_pos).mpr (by linarith))
      rw [hχ1, one_mul, one_mul]
      exact le_of_lt hq_Φ1
    have hset_le_tot : (∫ q in B_small, Ψ_δ q) ≤ ∫ q : SpacetimePt4, Ψ_δ q :=
      setIntegral_le_integral hΨ_int (Eventually.of_forall hΨ_nn)
    have hI₀_le_Cδ : I₀ ≤ C_slab * δ := le_trans hI₀_le_set (le_trans hset_le_tot hΨ_le)
    have hδ_le_I₀ : δ ≤ I₀ / (2 * (C_slab + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hmul_I₀' : 2 * (C_slab * δ) + 2 * δ ≤ I₀ := by
      calc 2 * (C_slab * δ) + 2 * δ = δ * (2 * (C_slab + 1)) := by ring
        _ ≤ I₀ := (le_div_iff₀ (by linarith only [hC_slab_nn] : 0 < 2 * (C_slab + 1))).mp hδ_le_I₀
    have hCδ_nn : 0 ≤ C_slab * δ := mul_nonneg hC_slab_nn (le_of_lt hδ_pos)
    linarith only [hI₀_le_Cδ, hmul_I₀', hCδ_nn, hδ_pos]
  intro α β μ ν
  have hqU : q_test ∈ U :=
    hball_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hq_ball))
  have hId := (g4_mul_inv_of_lorentzian hlor hqU).2.1
  have hraise :
      (∑ κ : Fin 4, (g4 q_test)⁻¹ α κ * riemannCov4 g4 q_test κ β μ ν) =
      riemann4 g4 q_test α β μ ν := by
    unfold riemannCov4
    have h1 :
        (∑ κ : Fin 4, (g4 q_test)⁻¹ α κ * ∑ ρ : Fin 4, g4 q_test κ ρ * riemann4 g4 q_test ρ β μ ν) =
        ∑ ρ : Fin 4, (∑ κ : Fin 4, (g4 q_test)⁻¹ α κ * g4 q_test κ ρ) * riemann4 g4 q_test ρ β μ ν := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    have hd : ∀ ρ : Fin 4,
        (∑ κ : Fin 4, (g4 q_test)⁻¹ α κ * g4 q_test κ ρ) = if α = ρ then 1 else 0 :=
      fun ρ => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId α) ρ
    simp_rw [hd]; simp
  rw [← hraise]
  simp [hRcov_q0]

/-! #### Section 2.2A: Normalized `dτ`-gradient ODE trajectories, Cauchy-slice hitting, and flow continuity -/

/-- Future-directed timelike vector field `V_norm(p) = (1 / κ(p)²) • T_time(p)` normalized so that
`dτ(V_norm) ≡ 1` on `U`. -/
def normalizedTimeVec4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p : SpacetimePt4) : SpacetimePt4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    timeGradVec4 g4 τ p μ / (timeGradNorm4 g4 τ p) ^ 2

lemma contDiffOn_spacetimePt4_of_coords {n : WithTop ℕ∞} {U : Set SpacetimePt4}
    {V : SpacetimePt4 → SpacetimePt4}
    (hV : ∀ μ : Fin 4, ContDiffOn ℝ n (fun p => V p μ) U) :
    ContDiffOn ℝ n V U := by
  have heq : V = fun p => ∑ μ : Fin 4, (V p μ) • basisE4 μ := by
    ext p α
    fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
  rw [heq]
  exact ContDiffOn.sum fun μ _ => (hV μ).smul contDiffOn_const

lemma normalizedTimeVec4_props {g4 : Sym2Field4} {U : Set SpacetimePt4} {τ : SpacetimePt4 → ℝ}
    (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    (hτ_cd : ContDiffOn ℝ 3 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0) :
    ContDiffOn ℝ 2 (normalizedTimeVec4 g4 τ) U ∧
    (∀ p ∈ U, ∑ α : Fin 4, pderivE4 α τ p * normalizedTimeVec4 g4 τ p α = 1) ∧
    (∀ p ∈ U, ∀ α : Fin 4,
      ∑ β : Fin 4, g4 p α β * normalizedTimeVec4 g4 τ p β =
        - pderivE4 α τ p / (timeGradNorm4 g4 τ p) ^ 2) ∧
    (∀ p ∈ U,
      dotProduct (fun α => normalizedTimeVec4 g4 τ p α)
        ((g4 p).mulVec (fun α => normalizedTimeVec4 g4 τ p α)) =
        - 1 / (timeGradNorm4 g4 τ p) ^ 2) ∧
    (∀ p ∈ U,
      dotProduct (fun α => normalizedTimeVec4 g4 τ p α)
        ((g4 p).mulVec (fun μ => - ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p)) = -1) := by
  have hginv3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => (g4 p)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg4 fun p hp => ne_of_lt (hlor.det_neg p hp)
  have hdτ2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (pderivE4 α τ) U :=
    fun α => contDiffOn_pderivE4 hU (n := 2) hτ_cd α
  have hT2 : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun p => timeGradVec4 g4 τ p μ) U := fun μ =>
    (ContDiffOn.sum fun ν _ => ((hginv3 μ ν).of_le (by decide)).mul (hdτ2 ν)).neg
  have hS2 : ContDiffOn ℝ 2
      (fun p => - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p) U :=
    (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
      (((hginv3 α β).of_le (by decide)).mul (hdτ2 α)).mul (hdτ2 β)).neg
  have hV_coord : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun p => normalizedTimeVec4 g4 τ p μ) U := by
    intro μ
    refine ContDiffOn.congr ((hT2 μ).div hS2 fun p hp => ne_of_gt (neg_pos.mpr (htimelike p hp))) ?_
    intro p hp
    have hS_pos : 0 < - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p :=
      neg_pos.mpr (htimelike p hp)
    dsimp [normalizedTimeVec4, timeGradNorm4]
    rw [Real.sq_sqrt (le_of_lt hS_pos)]
  refine ⟨contDiffOn_spacetimePt4_of_coords hV_coord, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hκ_pos, hudτ, _, _, _⟩ := observerU4_identities hlor htimelike hp
    have hκ_ne : timeGradNorm4 g4 τ p ≠ 0 := ne_of_gt hκ_pos
    have hv : ∀ α : Fin 4,
        normalizedTimeVec4 g4 τ p α = observerU4 g4 τ p α / timeGradNorm4 g4 τ p := by
      intro α; dsimp [normalizedTimeVec4, observerU4]; field_simp [hκ_ne]
    simp_rw [hv]
    have h1 :
        (∑ α : Fin 4, pderivE4 α τ p * (observerU4 g4 τ p α / timeGradNorm4 g4 τ p)) =
        (∑ α : Fin 4, observerU4 g4 τ p α * pderivE4 α τ p) / timeGradNorm4 g4 τ p := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1, hudτ, div_self hκ_ne]
  · intro p hp α
    obtain ⟨hκ_pos, _, hgu, _, _⟩ := observerU4_identities hlor htimelike hp
    have hκ_ne : timeGradNorm4 g4 τ p ≠ 0 := ne_of_gt hκ_pos
    have hv : ∀ β : Fin 4,
        normalizedTimeVec4 g4 τ p β = observerU4 g4 τ p β / timeGradNorm4 g4 τ p := by
      intro β; dsimp [normalizedTimeVec4, observerU4]; field_simp [hκ_ne]
    simp_rw [hv]
    have h1 :
        (∑ β : Fin 4, g4 p α β * (observerU4 g4 τ p β / timeGradNorm4 g4 τ p)) =
        (∑ β : Fin 4, g4 p α β * observerU4 g4 τ p β) / timeGradNorm4 g4 τ p := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1, hgu α]
    field_simp [hκ_ne]
  · intro p hp
    obtain ⟨hκ_pos, _, _, huu, _⟩ := observerU4_identities hlor htimelike hp
    have hκ_ne : timeGradNorm4 g4 τ p ≠ 0 := ne_of_gt hκ_pos
    have hv : ∀ α : Fin 4,
        normalizedTimeVec4 g4 τ p α = observerU4 g4 τ p α / timeGradNorm4 g4 τ p := by
      intro α; dsimp [normalizedTimeVec4, observerU4]; field_simp [hκ_ne]
    simp only [dotProduct, Matrix.mulVec]
    simp_rw [hv]
    have h1 :
        (∑ α : Fin 4, (observerU4 g4 τ p α / timeGradNorm4 g4 τ p) *
          ∑ β : Fin 4, g4 p α β * (observerU4 g4 τ p β / timeGradNorm4 g4 τ p)) =
        (∑ α : Fin 4, ∑ β : Fin 4, g4 p α β * observerU4 g4 τ p α * observerU4 g4 τ p β) /
          (timeGradNorm4 g4 τ p) ^ 2 := by
      simp only [Fin.sum_univ_four]; field_simp [hκ_ne]
    rw [h1, huu]
  · intro p hp
    obtain ⟨hκ_pos, _, _, huu, _⟩ := observerU4_identities hlor htimelike hp
    have hκ_ne : timeGradNorm4 g4 τ p ≠ 0 := ne_of_gt hκ_pos
    have hv : ∀ α : Fin 4,
        normalizedTimeVec4 g4 τ p α = observerU4 g4 τ p α / timeGradNorm4 g4 τ p := by
      intro α; dsimp [normalizedTimeVec4, observerU4]; field_simp [hκ_ne]
    have hT : ∀ μ : Fin 4,
        (- ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) =
        observerU4 g4 τ p μ * timeGradNorm4 g4 τ p := by
      intro μ; dsimp [observerU4, timeGradVec4]; field_simp [hκ_ne]
    simp only [dotProduct, Matrix.mulVec]
    simp_rw [hv, hT]
    have h1 :
        (∑ α : Fin 4, (observerU4 g4 τ p α / timeGradNorm4 g4 τ p) *
          ∑ β : Fin 4, g4 p α β * (observerU4 g4 τ p β * timeGradNorm4 g4 τ p)) =
        ∑ α : Fin 4, ∑ β : Fin 4, g4 p α β * observerU4 g4 τ p α * observerU4 g4 τ p β := by
      simp only [Fin.sum_univ_four]; field_simp [hκ_ne]
    rw [h1, huu]

/-- Any `C¹` map on an open set `U` is globally `LipschitzOnWith` on any compact subset `K ⊆ U`. -/
lemma exists_lipschitzOnWith_compact_of_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {V : E → F} (hV : ContDiffOn ℝ 1 V U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip V K := by
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ p : E × E, p.1 ∈ K ∧ p.2 ∈ K ∧
      ((n : ℝ≥0) : ℝ) * dist p.1 p.2 < dist (V p.1) (V p.2) := by
    intro n
    by_contra hn
    simp only [not_exists, not_and, not_lt] at hn
    apply hnot ⟨(n : ℝ≥0), LipschitzOnWith.of_dist_le_mul fun x hx y hy => hn (x, y) hx hy⟩
  choose p hp1 hp2 hp_gt using hseq
  have hK2 : IsCompact (K ×ˢ K) := hK.prod hK
  obtain ⟨q, hq_mem, φ, hφ_mono, hφ_tend⟩ := hK2.tendsto_subseq fun n => ⟨hp1 n, hp2 n⟩
  by_cases hdiag : q.1 = q.2
  · have hqU : q.1 ∈ U := hKU hq_mem.1
    obtain ⟨L_loc, s_loc, hs_nhds, hL_lip⟩ := (hV.contDiffAt (hU.mem_nhds hqU)).exists_lipschitzOnWith
    obtain ⟨r_loc, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
    have ht1 : Tendsto (fun k => (p (φ k)).1) atTop (nhds q.1) :=
      (continuous_fst.tendsto q).comp hφ_tend
    have ht2 : Tendsto (fun k => (p (φ k)).2) atTop (nhds q.1) := by
      rw [hdiag]
      exact (continuous_snd.tendsto q).comp hφ_tend
    have hev1 : ∀ᶠ k in atTop, (p (φ k)).1 ∈ Metric.ball q.1 r_loc :=
      ht1.eventually (Metric.ball_mem_nhds q.1 hr_pos)
    have hev2 : ∀ᶠ k in atTop, (p (φ k)).2 ∈ Metric.ball q.1 r_loc :=
      ht2.eventually (Metric.ball_mem_nhds q.1 hr_pos)
    have hev3 : ∀ᶠ k in atTop, (L_loc : ℝ) ≤ (φ k : ℝ) := by
      have hnat : Tendsto (fun k : ℕ => (φ k : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ_mono.tendsto_atTop
      exact hnat.eventually (eventually_ge_atTop (L_loc : ℝ))
    obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
    have hle := hL_lip.dist_le_mul _ (hr_sub hk1) _ (hr_sub hk2)
    have hgt := hp_gt (φ k)
    have hmul_le : (L_loc : ℝ) * dist (p (φ k)).1 (p (φ k)).2 ≤
        ((φ k : ℝ≥0) : ℝ) * dist (p (φ k)).1 (p (φ k)).2 :=
      mul_le_mul_of_nonneg_right hk3 dist_nonneg
    linarith
  · have hd_pos : 0 < dist q.1 q.2 := dist_pos.mpr hdiag
    obtain ⟨M_V, hM_V⟩ := hK.exists_bound_of_continuousOn (hV.continuousOn.mono hKU)
    have hdist_tend : Tendsto (fun k => dist (p (φ k)).1 (p (φ k)).2) atTop (nhds (dist q.1 q.2)) :=
      (continuous_dist.tendsto q).comp hφ_tend
    have hev_d : ∀ᶠ k in atTop, dist q.1 q.2 / 2 < dist (p (φ k)).1 (p (φ k)).2 :=
      hdist_tend.eventually ((isOpen_lt' (dist q.1 q.2 / 2)).mem_nhds (half_lt_self hd_pos))
    let N_big : ℝ := (2 * max M_V 0 + 1) / (dist q.1 q.2 / 2)
    have hev_N : ∀ᶠ k in atTop, N_big ≤ (φ k : ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ_mono.tendsto_atTop).eventually
        (eventually_ge_atTop N_big)
    obtain ⟨k, hkd, hkN⟩ := (hev_d.and hev_N).exists
    have hgt := hp_gt (φ k)
    have hub : dist (V (p (φ k)).1) (V (p (φ k)).2) ≤ 2 * max M_V 0 := by
      rw [dist_eq_norm]
      calc ‖V (p (φ k)).1 - V (p (φ k)).2‖
          ≤ ‖V (p (φ k)).1‖ + ‖V (p (φ k)).2‖ := norm_sub_le _ _
        _ ≤ max M_V 0 + max M_V 0 := add_le_add
            (le_trans (hM_V _ (hp1 (φ k))) (le_max_left _ _))
            (le_trans (hM_V _ (hp2 (φ k))) (le_max_left _ _))
        _ = 2 * max M_V 0 := by ring
    have hlb : 2 * max M_V 0 + 1 < ((φ k : ℝ≥0) : ℝ) * dist (p (φ k)).1 (p (φ k)).2 := by
      have hN_pos : 0 < N_big := div_pos (by positivity) (half_pos hd_pos)
      calc 2 * max M_V 0 + 1
          = N_big * (dist q.1 q.2 / 2) := by
              dsimp [N_big]; field_simp [ne_of_gt (half_pos hd_pos)]
        _ < N_big * dist (p (φ k)).1 (p (φ k)).2 :=
              mul_lt_mul_of_pos_left hkd hN_pos
        _ ≤ ((φ k : ℝ≥0) : ℝ) * dist (p (φ k)).1 (p (φ k)).2 :=
              mul_le_mul_of_nonneg_right hkN dist_nonneg
    linarith

/-- Every compact `K ⊆ U` in an open set `U` admits `r_margin > 0` such that the `2 * r_margin`
closed thickening `{z | ∃ y ∈ K, dist z y ≤ 2 * r_margin}` is compact and contained in `U`. -/
lemma exists_compact_thickening_subset_open4
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {U : Set E} (hU : IsOpen U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r_margin : ℝ, 0 < r_margin ∧
      IsCompact {z : E | ∃ y ∈ K, dist z y ≤ r_margin} ∧
      IsCompact {z : E | ∃ y ∈ K, dist z y ≤ 2 * r_margin} ∧
      {z : E | ∃ y ∈ K, dist z y ≤ 2 * r_margin} ⊆ U := by
  have hthick_cpt : ∀ ρ : ℝ, IsCompact {z : E | ∃ y ∈ K, dist z y ≤ ρ} := by
    intro ρ
    by_cases hK_emp : K = ∅
    · subst hK_emp; simp
    · by_cases hρ : 0 ≤ ρ
      · have himg : {z : E | ∃ y ∈ K, dist z y ≤ ρ} =
            (fun p : E × E => p.1 + p.2) '' (K ×ˢ Metric.closedBall (0 : E) ρ) := by
          ext z
          simp only [Set.mem_image, Set.mem_prod, Metric.mem_closedBall,
            dist_zero_right, Prod.exists]
          constructor
          · rintro ⟨y, hy, hzy⟩
            refine ⟨y, z - y, ⟨hy, ?_⟩, add_sub_cancel y z⟩
            simpa [dist_eq_norm] using hzy
          · rintro ⟨y, v, ⟨hy, hv⟩, rfl⟩
            refine ⟨y, hy, ?_⟩
            simpa [dist_eq_norm] using hv
        rw [himg]
        exact (hK.prod (isCompact_closedBall (0 : E) ρ)).image (continuous_fst.add continuous_snd)
      · have hemp : {z : E | ∃ y ∈ K, dist z y ≤ ρ} = ∅ := by
          ext z
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨y, _, hzy⟩
          linarith [dist_nonneg (x := z) (y := y)]
        rw [hemp]; exact isCompact_empty
  by_cases hK_ne : K.Nonempty
  · have hrad : ∀ x : E, ∃ r : ℝ, 0 < r ∧ (x ∈ K → Metric.ball x (3 * r) ⊆ U) := by
      intro x
      by_cases hx : x ∈ K
      · obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
        exact ⟨R / 3, by linarith, fun _ =>
          by simpa [mul_div_cancel₀ R (by norm_num : (3 : ℝ) ≠ 0)] using hR_sub⟩
      · exact ⟨1, zero_lt_one, fun h => (hx h).elim⟩
    choose r hr_pos hr_sub using hrad
    obtain ⟨t, hK_cov⟩ := hK.elim_finite_subcover
      (fun x : K => Metric.ball (x : E) (r x))
      (fun _ => Metric.isOpen_ball)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x)⟩)
    obtain ⟨x₀, hx₀K⟩ := hK_ne
    have ht_ne : t.Nonempty := by
      obtain ⟨x, hxt, _⟩ := Set.mem_iUnion₂.mp (hK_cov hx₀K)
      exact ⟨x, hxt⟩
    let r_min : ℝ := t.inf' ht_ne (fun x : K => r x)
    have hr_min_pos : 0 < r_min :=
      (Finset.lt_inf'_iff ht_ne).mpr fun x _ => hr_pos x
    refine ⟨r_min / 2, half_pos hr_min_pos, hthick_cpt (r_min / 2), hthick_cpt (2 * (r_min / 2)), ?_⟩
    rintro z ⟨y, hyK, hzy⟩
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (hK_cov hyK)
    have hrx : r_min ≤ r x := Finset.inf'_le (fun u : K => r u) hxt
    apply hr_sub x x.2
    rw [Metric.mem_ball] at hyx ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < 2 * (r_min / 2) + r x := add_lt_add_of_le_of_lt hzy hyx
      _ = r_min + r x := by ring
      _ ≤ 3 * r x := by linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    refine ⟨1, zero_lt_one, by simp, by simp, ?_⟩
    simp

/-- Local existence inside open `U` for an autonomous `C¹` vector field `V : SpacetimePt4 → SpacetimePt4`. -/
private lemma exists_local_ode_in_open4 {U : Set SpacetimePt4} (hU : IsOpen U)
    {V : SpacetimePt4 → SpacetimePt4} (hV : ContDiffOn ℝ 1 V U)
    {x₀ : SpacetimePt4} (hx₀ : x₀ ∈ U) :
    ∃ (ε r : ℝ), 0 < ε ∧ 0 < r ∧ Metric.closedBall x₀ r ⊆ U ∧
      ∀ (t₀ : ℝ), ∀ x ∈ Metric.closedBall x₀ r,
        ∃ α : ℝ → SpacetimePt4,
          α t₀ = x ∧
          (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), α t ∈ U) ∧
          (∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
            HasDerivWithinAt α (V (α t)) (Icc (t₀ - ε) (t₀ + ε)) t) := by
  obtain ⟨R_U, hR_U_pos, hR_U_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨K_lip, s_loc, hs_nhds, hL_lip⟩ := (hV.contDiffAt (hU.mem_nhds hx₀)).exists_lipschitzOnWith
  obtain ⟨R_L, hR_L_pos, hR_L_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  let a_real : ℝ := min (R_U / 2) (R_L / 2)
  have ha_pos : 0 < a_real := lt_min (half_pos hR_U_pos) (half_pos hR_L_pos)
  have hball_U : Metric.closedBall x₀ a_real ⊆ U :=
    subset_trans (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR_U_pos)))
      hR_U_sub
  have hball_L : Metric.closedBall x₀ a_real ⊆ s_loc :=
    subset_trans (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR_L_pos)))
      hR_L_sub
  have hlip_ball : LipschitzOnWith K_lip V (Metric.closedBall x₀ a_real) :=
    hL_lip.mono hball_L
  let L_real : ℝ := (K_lip : ℝ) * a_real + ‖V x₀‖ + 1
  have hL_pos : 0 < L_real := by dsimp [L_real]; positivity
  have hnorm_bd : ∀ y ∈ Metric.closedBall x₀ a_real, ‖V y‖ ≤ L_real := by
    intro y hy
    have h1 : ‖V y - V x₀‖ ≤ (K_lip : ℝ) * ‖y - x₀‖ :=
      hlip_ball.norm_sub_le hy (Metric.mem_closedBall_self (le_of_lt ha_pos))
    have h2 : ‖y - x₀‖ ≤ a_real := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    calc ‖V y‖ ≤ ‖V y - V x₀‖ + ‖V x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ (K_lip : ℝ) * ‖y - x₀‖ + ‖V x₀‖ := add_le_add_left h1 _
      _ ≤ (K_lip : ℝ) * a_real + ‖V x₀‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg K_lip)) _
      _ ≤ L_real := by dsimp [L_real]; linarith
  let r_real : ℝ := a_real / 2
  have hr_pos : 0 < r_real := half_pos ha_pos
  let ε : ℝ := r_real / (2 * L_real)
  have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
  let a_nn : ℝ≥0 := ⟨a_real, le_of_lt ha_pos⟩
  let r_nn : ℝ≥0 := ⟨r_real, le_of_lt hr_pos⟩
  let L_nn : ℝ≥0 := ⟨L_real, le_of_lt hL_pos⟩
  refine ⟨ε, r_real, hε_pos, hr_pos,
    subset_trans (Metric.closedBall_subset_closedBall (half_le_self (le_of_lt ha_pos))) hball_U,
    fun t₀ x hx => ?_⟩
  have ht₀_mem : t₀ ∈ Icc (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  let t₀_sub : Icc (t₀ - ε) (t₀ + ε) := ⟨t₀, ht₀_mem⟩
  have hPL : IsPicardLindelof (fun _ : ℝ => V) t₀_sub x₀ a_nn r_nn L_nn K_lip := by
    refine IsPicardLindelof.of_time_independent
      (fun y hy => hnorm_bd y hy) hlip_ball ?_
    change L_real * max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) ≤ a_real - r_real
    have hmax : max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) = ε := by
      have h1 : (t₀ + ε) - t₀ = ε := by ring
      have h2 : t₀ - (t₀ - ε) = ε := by ring
      rw [h1, h2, max_self]
    rw [hmax]
    dsimp [ε, r_real]
    field_simp [ne_of_gt hL_pos]
    linarith
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hx
  let α : ℝ → SpacetimePt4 := β.compProj
  have hα_memU : ∀ t : ℝ, α t ∈ U :=
    fun t => hball_U (β.compProj_mem_closedBall hPL.mul_max_le (t := t))
  have hα_eq : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), α t = ODE.picard (fun _ : ℝ => V) t₀ x α t := by
    intro t ht
    have h1 : β.compProj t = β ⟨t, ht⟩ := ODE.FunSpace.compProj_of_mem ht
    have h2 : β ⟨t, ht⟩ = ODE.picard (fun _ : ℝ => V) t₀ x β.compProj t :=
      (ODE.FunSpace.isFixedPt_next_iff hPL hx).mp hβ ⟨t, ht⟩
    exact h1.trans h2
  have hα0 : α t₀ = x := by
    rw [hα_eq t₀ ht₀_mem, ODE.picard_apply₀]
  have hf_cont : ContinuousOn (Function.uncurry (fun _ : ℝ => V))
      (Icc (t₀ - ε) (t₀ + ε) ×ˢ U) :=
    hV.continuousOn.comp continuousOn_snd fun p hp => hp.2
  refine ⟨α, hα0, fun t _ => hα_memU t, fun t ht => ?_⟩
  have hpic_d := ODE.hasDerivWithinAt_picard_Icc ht₀_mem hf_cont
    β.continuous_compProj.continuousOn (fun s _ => hα_memU s) x ht
  exact hpic_d.congr (fun s hs => hα_eq s hs) (hα_eq t ht)

/-- Two-sided Grönwall trajectory distance estimate on `[A, B]` (`t₀ ∈ [A, B]`) for an autonomous
vector field `V` that is `K_lip`-Lipschitz on `S`. -/
lemma ode_dist_le_on_Icc4 {V : SpacetimePt4 → SpacetimePt4}
    {S : Set SpacetimePt4} {K_lip : ℝ≥0} (hlip : LipschitzOnWith K_lip V S)
    {f g : ℝ → SpacetimePt4} {A B t₀ δ : ℝ} (ht₀ : t₀ ∈ Icc A B)
    (hf_d : ∀ t ∈ Icc A B, HasDerivWithinAt f (V (f t)) (Icc A B) t)
    (hf_S : ∀ t ∈ Icc A B, f t ∈ S)
    (hg_d : ∀ t ∈ Icc A B, HasDerivWithinAt g (V (g t)) (Icc A B) t)
    (hg_S : ∀ t ∈ Icc A B, g t ∈ S)
    (hδ : dist (f t₀) (g t₀) ≤ δ) :
    ∀ t ∈ Icc A B, dist (f t) (g t) ≤ δ * Real.exp ((K_lip : ℝ) * |t - t₀|) := by
  have hf_cont : ContinuousOn f (Icc A B) := fun t ht => (hf_d t ht).continuousWithinAt
  have hg_cont : ContinuousOn g (Icc A B) := fun t ht => (hg_d t ht).continuousWithinAt
  intro t ht
  by_cases hge : t₀ ≤ t
  · have hsub : Icc t₀ B ⊆ Icc A B := Icc_subset_Icc ht₀.1 le_rfl
    have hf_ici : ∀ s ∈ Ico t₀ B, HasDerivWithinAt f (V (f s)) (Ici s) s := by
      intro s hs
      have hnhds : Icc A B ∈ nhdsWithin s (Ici s) := by
        rw [mem_nhdsWithin]
        refine ⟨Iio B, isOpen_Iio, hs.2, fun r ⟨hr_lt, hr_ge⟩ => ?_⟩
        exact ⟨le_trans ht₀.1 (le_trans hs.1 hr_ge), le_of_lt hr_lt⟩
      exact (hf_d s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin hnhds
    have hg_ici : ∀ s ∈ Ico t₀ B, HasDerivWithinAt g (V (g s)) (Ici s) s := by
      intro s hs
      have hnhds : Icc A B ∈ nhdsWithin s (Ici s) := by
        rw [mem_nhdsWithin]
        refine ⟨Iio B, isOpen_Iio, hs.2, fun r ⟨hr_lt, hr_ge⟩ => ?_⟩
        exact ⟨le_trans ht₀.1 (le_trans hs.1 hr_ge), le_of_lt hr_lt⟩
      exact (hg_d s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin hnhds
    have hbd := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ : ℝ => V) (s := fun _ : ℝ => S) (K := K_lip)
      (fun _ _ => hlip)
      (hf_cont.mono hsub) hf_ici (fun s hs => hf_S s (hsub (Ico_subset_Icc_self hs)))
      (hg_cont.mono hsub) hg_ici (fun s hs => hg_S s (hsub (Ico_subset_Icc_self hs)))
      hδ t ⟨hge, ht.2⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hge)]
  · have hle : t ≤ t₀ := le_of_not_ge hge
    let f_rev : ℝ → SpacetimePt4 := fun s => f (t₀ - s)
    let g_rev : ℝ → SpacetimePt4 := fun s => g (t₀ - s)
    have hmap : MapsTo (fun s : ℝ => t₀ - s) (Icc 0 (t₀ - A)) (Icc A B) := by
      intro s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
    have hlip_neg : LipschitzOnWith K_lip (fun x => - V x) S := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      simpa [dist_neg_neg] using hlip.dist_le_mul x hx y hy
    have hf_rev_ici : ∀ s ∈ Ico 0 (t₀ - A),
        HasDerivWithinAt f_rev (- V (f_rev s)) (Ici s) s := by
      intro s hs
      have hts_mem : t₀ - s ∈ Icc A B := hmap (Ico_subset_Icc_self hs)
      have hsub_d : HasDerivAt (fun r : ℝ => t₀ - r) (-1 : ℝ) s :=
        ((hasDerivAt_const s t₀).fun_sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)
      have hnhds : Icc 0 (t₀ - A) ∈ nhdsWithin s (Ici s) := by
        rw [mem_nhdsWithin]
        refine ⟨Iio (t₀ - A), isOpen_Iio, hs.2, fun r ⟨hr_lt, hr_ge⟩ => ?_⟩
        exact ⟨le_trans hs.1 hr_ge, le_of_lt hr_lt⟩
      have hcomp := ((hf_d (t₀ - s) hts_mem).scomp s hsub_d.hasDerivWithinAt hmap).mono_of_mem_nhdsWithin hnhds
      exact (hcomp.congr (fun _ _ => rfl) rfl).congr_deriv (neg_one_smul ℝ _)
    have hg_rev_ici : ∀ s ∈ Ico 0 (t₀ - A),
        HasDerivWithinAt g_rev (- V (g_rev s)) (Ici s) s := by
      intro s hs
      have hts_mem : t₀ - s ∈ Icc A B := hmap (Ico_subset_Icc_self hs)
      have hsub_d : HasDerivAt (fun r : ℝ => t₀ - r) (-1 : ℝ) s :=
        ((hasDerivAt_const s t₀).fun_sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)
      have hnhds : Icc 0 (t₀ - A) ∈ nhdsWithin s (Ici s) := by
        rw [mem_nhdsWithin]
        refine ⟨Iio (t₀ - A), isOpen_Iio, hs.2, fun r ⟨hr_lt, hr_ge⟩ => ?_⟩
        exact ⟨le_trans hs.1 hr_ge, le_of_lt hr_lt⟩
      have hcomp := ((hg_d (t₀ - s) hts_mem).scomp s hsub_d.hasDerivWithinAt hmap).mono_of_mem_nhdsWithin hnhds
      exact (hcomp.congr (fun _ _ => rfl) rfl).congr_deriv (neg_one_smul ℝ _)
    have hsub_cont : ContinuousOn (fun s : ℝ => t₀ - s) (Icc 0 (t₀ - A)) :=
      (continuous_const.sub continuous_id : Continuous fun s : ℝ => t₀ - s).continuousOn
    have hbd : dist (f_rev (t₀ - t)) (g_rev (t₀ - t)) ≤
        δ * Real.exp ((K_lip : ℝ) * ((t₀ - t) - 0)) :=
      dist_le_of_trajectories_ODE_of_mem
        (v := fun _ : ℝ => fun x => - V x) (s := fun _ : ℝ => S) (K := K_lip)
        (fun _ _ => hlip_neg)
        (hf_cont.comp hsub_cont hmap)
        hf_rev_ici (fun s hs => hf_S (t₀ - s) (hmap (Ico_subset_Icc_self hs)))
        (hg_cont.comp hsub_cont hmap)
        hg_rev_ici (fun s hs => hg_S (t₀ - s) (hmap (Ico_subset_Icc_self hs)))
        (by simpa [f_rev, g_rev] using hδ) (t₀ - t) ⟨by linarith, by linarith [ht.1]⟩
    have heq_f : f_rev (t₀ - t) = f t := by dsimp [f_rev]; congr 1; ring
    have heq_g : g_rev (t₀ - t) = g t := by dsimp [g_rev]; congr 1; ring
    rw [heq_f, heq_g, sub_zero] at hbd
    rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

lemma ode_unique_on_Icc4 {U : Set SpacetimePt4} (hU : IsOpen U)
    {V : SpacetimePt4 → SpacetimePt4} (hV : ContDiffOn ℝ 1 V U)
    {f g : ℝ → SpacetimePt4} {A B t₀ : ℝ} (ht₀ : t₀ ∈ Icc A B)
    (hf_d : ∀ t ∈ Icc A B, HasDerivWithinAt f (V (f t)) (Icc A B) t)
    (hf_U : ∀ t ∈ Icc A B, f t ∈ U)
    (hg_d : ∀ t ∈ Icc A B, HasDerivWithinAt g (V (g t)) (Icc A B) t)
    (hg_U : ∀ t ∈ Icc A B, g t ∈ U)
    (heq0 : f t₀ = g t₀) :
    ∀ t ∈ Icc A B, f t = g t := by
  have hf_cont : ContinuousOn f (Icc A B) := fun t ht => (hf_d t ht).continuousWithinAt
  have hg_cont : ContinuousOn g (Icc A B) := fun t ht => (hg_d t ht).continuousWithinAt
  let K : Set SpacetimePt4 := (f '' Icc A B) ∪ (g '' Icc A B)
  have hK_cpt : IsCompact K := (isCompact_Icc.image_of_continuousOn hf_cont).union
    (isCompact_Icc.image_of_continuousOn hg_cont)
  have hKU : K ⊆ U := by
    rintro z (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hf_U s hs
    · exact hg_U s hs
  obtain ⟨K_lip, hlip⟩ := exists_lipschitzOnWith_compact_of_contDiffOn hU hV hK_cpt hKU
  intro t ht
  have h0 : dist (f t) (g t) ≤ 0 * Real.exp ((K_lip : ℝ) * |t - t₀|) :=
    ode_dist_le_on_Icc4 hlip ht₀ hf_d
      (fun s hs => Or.inl ⟨s, hs, rfl⟩) hg_d (fun s hs => Or.inr ⟨s, hs, rfl⟩)
      (by simp [heq0]) t ht
  rw [zero_mul] at h0
  exact dist_le_zero.mp h0

/-- Local ODE solution on an open interval `(a, b)` containing `0` starting at `p`. -/
def OdeSolOn4 (V : SpacetimePt4 → SpacetimePt4) (U : Set SpacetimePt4)
    (p : SpacetimePt4) (a b : ℝ) (γ : ℝ → SpacetimePt4) : Prop :=
  a < 0 ∧ 0 < b ∧ γ 0 = p ∧
  ∀ t ∈ Ioo a b, γ t ∈ U ∧ HasDerivAt γ (V (γ t)) t

/-- Maximal open existence domain `J_p ⊆ ℝ` of the autonomous ODE `c' = V(c)`, `c(0) = p` in `U`. -/
def odeMaxDomain4 (V : SpacetimePt4 → SpacetimePt4) (U : Set SpacetimePt4)
    (p : SpacetimePt4) : Set ℝ :=
  {t : ℝ | ∃ a b : ℝ, ∃ γ : ℝ → SpacetimePt4, OdeSolOn4 V U p a b γ ∧ t ∈ Ioo a b}

/-- Maximal trajectory `c_p : ℝ → SpacetimePt4` of `c' = V(c)`, `c(0) = p` in `U` (equal to `p`
outside `odeMaxDomain4 V U p`). -/
def odeMaxTraj4 (V : SpacetimePt4 → SpacetimePt4) (U : Set SpacetimePt4)
    (p : SpacetimePt4) (t : ℝ) : SpacetimePt4 :=
  open Classical in
  if h : t ∈ odeMaxDomain4 V U p then h.choose_spec.choose_spec.choose t else p

private lemma odeSolOn4_eq {U : Set SpacetimePt4} (hU : IsOpen U)
    {V : SpacetimePt4 → SpacetimePt4} (hV : ContDiffOn ℝ 1 V U)
    {p : SpacetimePt4} {a₁ b₁ a₂ b₂ : ℝ} {γ₁ γ₂ : ℝ → SpacetimePt4}
    (h1 : OdeSolOn4 V U p a₁ b₁ γ₁) (h2 : OdeSolOn4 V U p a₂ b₂ γ₂)
    {t : ℝ} (ht1 : t ∈ Ioo a₁ b₁) (ht2 : t ∈ Ioo a₂ b₂) :
    γ₁ t = γ₂ t := by
  let A : ℝ := min 0 t
  let B : ℝ := max 0 t
  have hsub1 : Icc A B ⊆ Ioo a₁ b₁ := fun s hs =>
    ⟨lt_of_lt_of_le (lt_min h1.1 ht1.1) hs.1, lt_of_le_of_lt hs.2 (max_lt h1.2.1 ht1.2)⟩
  have hsub2 : Icc A B ⊆ Ioo a₂ b₂ := fun s hs =>
    ⟨lt_of_lt_of_le (lt_min h2.1 ht2.1) hs.1, lt_of_le_of_lt hs.2 (max_lt h2.2.1 ht2.2)⟩
  exact ode_unique_on_Icc4 hU hV (t₀ := 0) ⟨min_le_left 0 t, le_max_left 0 t⟩
    (fun s hs => (h1.2.2.2 s (hsub1 hs)).2.hasDerivWithinAt)
    (fun s hs => (h1.2.2.2 s (hsub1 hs)).1)
    (fun s hs => (h2.2.2.2 s (hsub2 hs)).2.hasDerivWithinAt)
    (fun s hs => (h2.2.2.2 s (hsub2 hs)).1)
    (h1.2.2.1.trans h2.2.2.1.symm)
    t ⟨min_le_right 0 t, le_max_right 0 t⟩

lemma odeMaxTraj4_props {U : Set SpacetimePt4} (hU : IsOpen U)
    {V : SpacetimePt4 → SpacetimePt4} (hV : ContDiffOn ℝ 1 V U)
    {p : SpacetimePt4} (hp : p ∈ U) :
    IsOpen (odeMaxDomain4 V U p) ∧
    (0 : ℝ) ∈ odeMaxDomain4 V U p ∧
    Convex ℝ (odeMaxDomain4 V U p) ∧
    odeMaxTraj4 V U p 0 = p ∧
    (∀ t ∈ odeMaxDomain4 V U p,
      odeMaxTraj4 V U p t ∈ U ∧
      HasDerivAt (odeMaxTraj4 V U p) (V (odeMaxTraj4 V U p t)) t) ∧
    (∀ {a b : ℝ} {γ : ℝ → SpacetimePt4},
      OdeSolOn4 V U p a b γ →
        Ioo a b ⊆ odeMaxDomain4 V U p ∧
        ∀ t ∈ Ioo a b, odeMaxTraj4 V U p t = γ t) := by
  have hsub_eq : ∀ {a b : ℝ} {γ : ℝ → SpacetimePt4},
      OdeSolOn4 V U p a b γ →
        Ioo a b ⊆ odeMaxDomain4 V U p ∧
        ∀ t ∈ Ioo a b, odeMaxTraj4 V U p t = γ t := by
    intro a b γ hsol
    have hsub : Ioo a b ⊆ odeMaxDomain4 V U p := fun t ht => ⟨a, b, γ, hsol, ht⟩
    refine ⟨hsub, fun t ht => ?_⟩
    have ht_dom : t ∈ odeMaxDomain4 V U p := hsub ht
    have hdite : odeMaxTraj4 V U p t = ht_dom.choose_spec.choose_spec.choose t := by
      open Classical in
      simp only [odeMaxTraj4, ht_dom, ↓reduceDIte]
    rw [hdite]
    exact odeSolOn4_eq hU hV ht_dom.choose_spec.choose_spec.choose_spec.1 hsol
      ht_dom.choose_spec.choose_spec.choose_spec.2 ht
  have hopen : IsOpen (odeMaxDomain4 V U p) := by
    rw [isOpen_iff_forall_mem_open]
    rintro t ⟨a, b, γ, hsol, ht⟩
    exact ⟨Ioo a b, (hsub_eq hsol).1, isOpen_Ioo, ht⟩
  have h0_mem : (0 : ℝ) ∈ odeMaxDomain4 V U p := by
    obtain ⟨ε, r, hε_pos, hr_pos, _, hloc⟩ := exists_local_ode_in_open4 hU hV hp
    obtain ⟨α, hα0, hαU, hαd⟩ := hloc 0 p (Metric.mem_closedBall_self (le_of_lt hr_pos))
    have hsol : OdeSolOn4 V U p (-ε) ε α := by
      refine ⟨by linarith, hε_pos, hα0, fun t ht => ⟨hαU t (by simpa using Ioo_subset_Icc_self ht), ?_⟩⟩
      have hd := hαd t (by simpa using Ioo_subset_Icc_self ht)
      exact hd.hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    exact ⟨-ε, ε, α, hsol, ⟨by linarith, hε_pos⟩⟩
  have hconv : Convex ℝ (odeMaxDomain4 V U p) := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    rcases hx with ⟨ax, bx, γx, hsolx, htx⟩
    rcases hy with ⟨ay, by_, γy, hsoly, hty⟩
    by_cases hle : c₁ • x + c₂ • y ≤ 0
    · have hmin : min x y ≤ c₁ • x + c₂ • y := by
        calc min x y = (c₁ + c₂) * min x y := by rw [hsum, one_mul]
          _ = c₁ * min x y + c₂ * min x y := by ring
          _ ≤ c₁ * x + c₂ * y := add_le_add
              (mul_le_mul_of_nonneg_left (min_le_left x y) hc₁)
              (mul_le_mul_of_nonneg_left (min_le_right x y) hc₂)
      rcases min_cases x y with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
      · rw [hmin_eq] at hmin
        exact ⟨ax, bx, γx, hsolx, ⟨lt_of_lt_of_le htx.1 hmin, lt_of_le_of_lt hle hsolx.2.1⟩⟩
      · rw [hmin_eq] at hmin
        exact ⟨ay, by_, γy, hsoly, ⟨lt_of_lt_of_le hty.1 hmin, lt_of_le_of_lt hle hsoly.2.1⟩⟩
    · have hgt : 0 < c₁ • x + c₂ • y := lt_of_not_ge hle
      have hmax : c₁ • x + c₂ • y ≤ max x y := by
        calc c₁ * x + c₂ * y ≤ c₁ * max x y + c₂ * max x y := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left x y) hc₁)
              (mul_le_mul_of_nonneg_left (le_max_right x y) hc₂)
          _ = (c₁ + c₂) * max x y := by ring
          _ = max x y := by rw [hsum, one_mul]
      rcases max_cases x y with ⟨hmax_eq, _⟩ | ⟨hmax_eq, _⟩
      · rw [hmax_eq] at hmax
        exact ⟨ax, bx, γx, hsolx, ⟨lt_trans hsolx.1 hgt, lt_of_le_of_lt hmax htx.2⟩⟩
      · rw [hmax_eq] at hmax
        exact ⟨ay, by_, γy, hsoly, ⟨lt_trans hsoly.1 hgt, lt_of_le_of_lt hmax hty.2⟩⟩
  have h0_eq : odeMaxTraj4 V U p 0 = p := by
    rcases h0_mem with ⟨a, b, γ, hsol, h0_in⟩
    rw [(hsub_eq hsol).2 0 h0_in, hsol.2.2.1]
  refine ⟨hopen, h0_mem, hconv, h0_eq, fun t ht => ?_, fun hsol => hsub_eq hsol⟩
  rcases ht with ⟨a, b, γ, hsol, ht_in⟩
  have hev : odeMaxTraj4 V U p =ᶠ[nhds t] γ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_in] with s hs
    exact (hsub_eq hsol).2 s hs
  rw [(hsub_eq hsol).2 t ht_in]
  exact ⟨(hsol.2.2.2 t ht_in).1, (hsol.2.2.2 t ht_in).2.congr_of_eventuallyEq hev⟩

lemma contDiffOn_two_odeMaxTraj4 {U : Set SpacetimePt4} (hU : IsOpen U)
    {V : SpacetimePt4 → SpacetimePt4} (hV2 : ContDiffOn ℝ 2 V U)
    {p : SpacetimePt4} (hp : p ∈ U) :
    ContDiffOn ℝ 2 (odeMaxTraj4 V U p) (odeMaxDomain4 V U p) := by
  have hV1 : ContDiffOn ℝ 1 V U := hV2.of_le (by decide)
  obtain ⟨hopen, _, _, _, hderiv, _⟩ := odeMaxTraj4_props hU hV1 hp
  intro t ht
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen t ht
  let A : ℝ := t - δ / 2
  let B : ℝ := t + δ / 2
  have hIcc_sub : Icc A B ⊆ odeMaxDomain4 V U p := by
    intro s hs
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [A] at hs; linarith [hs.1], by dsimp [B] at hs; linarith [hs.2]⟩
  have hf_cd : ContDiffOn ℝ (2 : ℕ) (Function.uncurry (fun _ : ℝ => V)) (Icc A B ×ˢ U) :=
    hV2.comp contDiffOn_snd fun q hq => hq.2
  have hcd_Icc : ContDiffOn ℝ (2 : ℕ) (odeMaxTraj4 V U p) (Icc A B) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (2 : ℕ)) hf_cd
      (fun s hs => (hderiv s (hIcc_sub hs)).2.hasDerivWithinAt)
      (fun s hs => (hderiv s (hIcc_sub hs)).1)
  exact (hcd_Icc.contDiffAt (Icc_mem_nhds (by dsimp [A]; linarith) (by dsimp [B]; linarith))).contDiffWithinAt

/-- Every open convex subset `J ⊆ ℝ` containing `0` admits a `C²` strictly increasing surjection
`φ : ℝ → J` (`Set.range φ = J`, `0 < deriv φ u`) tending to the endpoints of `J` at `±∞`. -/
private lemma exists_smooth_reparam_open_convex4 {J : Set ℝ}
    (hopen : IsOpen J) (h0 : (0 : ℝ) ∈ J) (hconv : Convex ℝ J) :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ 2 φ ∧
      Set.range φ = J ∧
      (∀ u : ℝ, 0 < deriv φ u) ∧
      ((¬ BddAbove J → Tendsto φ atTop atTop) ∧
       (BddAbove J → Tendsto φ atTop (nhds (sSup J)))) ∧
      ((¬ BddBelow J → Tendsto φ atBot atBot) ∧
       (BddBelow J → Tendsto φ atBot (nhds (sInf J)))) := by
  have hne : J.Nonempty := ⟨0, h0⟩
  have hunb_below : ¬ BddBelow J → ∀ t < (0 : ℝ), t ∈ J := by
    intro hnb t ht
    have hnot_lb : ¬ t ∈ lowerBounds J := fun hlb => hnb ⟨t, hlb⟩
    change ¬ (∀ y ∈ J, t ≤ y) at hnot_lb
    simp only [not_forall, not_le] at hnot_lb
    obtain ⟨y, hyJ, hyt⟩ := hnot_lb
    exact hconv.ordConnected.out hyJ h0 ⟨le_of_lt hyt, le_of_lt ht⟩
  have hunb_above : ¬ BddAbove J → ∀ t > (0 : ℝ), t ∈ J := by
    intro hnb t ht
    have hnot_ub : ¬ t ∈ upperBounds J := fun hub => hnb ⟨t, hub⟩
    change ¬ (∀ y ∈ J, y ≤ t) at hnot_ub
    simp only [not_forall, not_le] at hnot_ub
    obtain ⟨y, hyJ, hty⟩ := hnot_ub
    exact hconv.ordConnected.out h0 hyJ ⟨le_of_lt ht, le_of_lt hty⟩
  have hbdd_below : BddBelow J →
      sInf J < 0 ∧ (∀ t ∈ J, sInf J < t) ∧ (∀ t ∈ Ioo (sInf J) 0, t ∈ J) := by
    intro hbb
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hm : - (δ / 2) ∈ J := by
      apply hδ_sub; rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ_pos)]; linarith
    have hinf_lt0 : sInf J < 0 := lt_of_le_of_lt (csInf_le hbb hm) (by linarith)
    refine ⟨hinf_lt0, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen t ht
      have h1 : t - ε / 2 ∈ J := by
        apply hε_sub; rw [Metric.mem_ball, Real.dist_eq]
        have : (t - ε / 2) - t = - (ε / 2) := by ring
        rw [this, abs_neg, abs_of_pos (half_pos hε_pos)]; linarith
      exact lt_of_le_of_lt (csInf_le hbb h1) (by linarith)
    · obtain ⟨y, hyJ, hyt⟩ := exists_lt_of_csInf_lt hne ht.1
      exact hconv.ordConnected.out hyJ h0 ⟨le_of_lt hyt, le_of_lt ht.2⟩
  have hbdd_above : BddAbove J →
      0 < sSup J ∧ (∀ t ∈ J, t < sSup J) ∧ (∀ t ∈ Ioo 0 (sSup J), t ∈ J) := by
    intro hba
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hp : δ / 2 ∈ J := by
      apply hδ_sub; rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ_pos)]; linarith
    have hsup_gt0 : 0 < sSup J := lt_of_lt_of_le (half_pos hδ_pos) (le_csSup hba hp)
    refine ⟨hsup_gt0, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen t ht
      have h1 : t + ε / 2 ∈ J := by
        apply hε_sub; rw [Metric.mem_ball, Real.dist_eq]
        have : (t + ε / 2) - t = ε / 2 := by ring
        rw [this, abs_of_pos (half_pos hε_pos)]; linarith
      exact lt_of_lt_of_le (by linarith) (le_csSup hba h1)
    · obtain ⟨y, hyJ, hty⟩ := exists_lt_of_lt_csSup hne ht.2
      exact hconv.ordConnected.out h0 hyJ ⟨le_of_lt ht.1, le_of_lt hty⟩
  by_cases hbb : BddBelow J
  · obtain ⟨ha_lt0, hJ_gt_a, hIoo_a⟩ := hbdd_below hbb
    let a : ℝ := sInf J
    by_cases hba : BddAbove J
    · obtain ⟨hb_gt0, hJ_lt_b, hIoo_b⟩ := hbdd_above hba
      let b : ℝ := sSup J
      have hab : a < b := lt_trans ha_lt0 hb_gt0
      have hJ_eq : J = Ioo a b := by
        ext t
        refine ⟨fun ht => ⟨hJ_gt_a t ht, hJ_lt_b t ht⟩, fun ⟨ht1, ht2⟩ => ?_⟩
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · exact hIoo_a t ⟨ht1, hlt⟩
        · exact h0
        · exact hIoo_b t ⟨hgt, ht2⟩
      let φ : ℝ → ℝ := fun u => a + (b - a) * (Real.exp u / (1 + Real.exp u))
      refine ⟨φ, ?_, ?_, ?_, ⟨fun h => (h hba).elim, fun _ => ?_⟩,
        ⟨fun h => (h hbb).elim, fun _ => ?_⟩⟩
      · exact contDiff_const.add (contDiff_const.mul
          (Real.contDiff_exp.div (contDiff_const.add Real.contDiff_exp) fun u => by positivity))
      · rw [hJ_eq]
        ext y
        simp only [Set.mem_range, Set.mem_Ioo]
        constructor
        · rintro ⟨u, rfl⟩
          have hden : 0 < 1 + Real.exp u := by positivity
          have hlt1 : Real.exp u / (1 + Real.exp u) < 1 := (div_lt_one hden).mpr (by linarith)
          have hgt0 : 0 < Real.exp u / (1 + Real.exp u) := div_pos (Real.exp_pos u) hden
          refine ⟨by nlinarith, ?_⟩
          have : (b - a) * (Real.exp u / (1 + Real.exp u)) < b - a := by nlinarith
          linarith
        · rintro ⟨hy1, hy2⟩
          let r : ℝ := (y - a) / (b - y)
          have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
          refine ⟨Real.log r, ?_⟩
          dsimp [φ]
          rw [Real.exp_log hr_pos]
          dsimp [r]
          have hby : b - y ≠ 0 := ne_of_gt (by linarith)
          have hba_ne : b - a ≠ 0 := ne_of_gt (by linarith)
          have hden : 1 + (y - a) / (b - y) ≠ 0 := ne_of_gt (by positivity)
          field_simp [hby, hba_ne, hden]
          ring
      · intro u
        have hden : 1 + Real.exp u ≠ 0 := ne_of_gt (by positivity)
        have hd_den : HasDerivAt (fun x => 1 + Real.exp x) (Real.exp u) u :=
          ((hasDerivAt_const u (1 : ℝ)).fun_add (Real.hasDerivAt_exp u)).congr_deriv (zero_add _)
        have hd_div : HasDerivAt (fun x => Real.exp x / (1 + Real.exp x))
            ((Real.exp u * (1 + Real.exp u) - Real.exp u * Real.exp u) / (1 + Real.exp u) ^ 2) u :=
          (Real.hasDerivAt_exp u).div hd_den hden
        have hd_φ : HasDerivAt φ
            (0 + (b - a) * ((Real.exp u * (1 + Real.exp u) - Real.exp u * Real.exp u) /
              (1 + Real.exp u) ^ 2)) u :=
          (hasDerivAt_const u a).fun_add (hd_div.const_mul (b - a))
        rw [hd_φ.deriv]
        have hnum : Real.exp u * (1 + Real.exp u) - Real.exp u * Real.exp u = Real.exp u := by ring
        rw [hnum, zero_add]
        exact mul_pos (sub_pos.mpr hab) (div_pos (Real.exp_pos u) (by positivity))
      · change Tendsto φ atTop (nhds b)
        have heq : φ = fun u => b - (b - a) / (1 + Real.exp u) := by
          ext u; dsimp [φ]
          have hden : 1 + Real.exp u ≠ 0 := ne_of_gt (by positivity)
          field_simp [hden]; ring
        rw [heq]
        have ht1 : Tendsto (fun u : ℝ => 1 + Real.exp u) atTop atTop :=
          Filter.tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop
        have ht2 : Tendsto (fun u : ℝ => (b - a) / (1 + Real.exp u)) atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := b - a)).mul ht1.inv_tendsto_atTop
        simpa using (tendsto_const_nhds (x := b)).sub ht2
      · change Tendsto φ atBot (nhds a)
        have ht1 : Tendsto (fun u : ℝ => Real.exp u / (1 + Real.exp u)) atBot (nhds (0 / (1 + 0))) :=
          Real.tendsto_exp_atBot.div ((tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_exp_atBot)
            (by norm_num)
        have ht2 := (tendsto_const_nhds (x := a)).add
          ((tendsto_const_nhds (x := b - a)).mul ht1)
        simpa [φ] using ht2
    · have hJ_eq : J = Ioi a := by
        ext t
        refine ⟨fun ht => hJ_gt_a t ht, fun ht => ?_⟩
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · exact hIoo_a t ⟨ht, hlt⟩
        · exact h0
        · exact hunb_above hba t hgt
      let φ : ℝ → ℝ := fun u => a + Real.exp u
      refine ⟨φ, contDiff_const.add Real.contDiff_exp, ?_, ?_,
        ⟨fun _ => Filter.tendsto_atTop_add_const_left atTop a Real.tendsto_exp_atTop,
         fun h => (hba h).elim⟩,
        ⟨fun h => (h hbb).elim, fun _ => ?_⟩⟩
      · rw [hJ_eq]
        ext y
        simp only [Set.mem_range, Set.mem_Ioi]
        refine ⟨by rintro ⟨u, rfl⟩; linarith [Real.exp_pos u], fun hy => ⟨Real.log (y - a), ?_⟩⟩
        dsimp [φ]; rw [Real.exp_log (sub_pos.mpr hy)]; ring
      · intro u
        have hd : HasDerivAt φ (0 + Real.exp u) u :=
          (hasDerivAt_const u a).add (Real.hasDerivAt_exp u)
        rw [hd.deriv, zero_add]
        exact Real.exp_pos u
      · simpa [φ, a] using (tendsto_const_nhds (x := a)).add Real.tendsto_exp_atBot
  · by_cases hba : BddAbove J
    · obtain ⟨hb_gt0, hJ_lt_b, hIoo_b⟩ := hbdd_above hba
      let b : ℝ := sSup J
      have hJ_eq : J = Iio b := by
        ext t
        refine ⟨fun ht => hJ_lt_b t ht, fun ht => ?_⟩
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · exact hunb_below hbb t hlt
        · exact h0
        · exact hIoo_b t ⟨hgt, ht⟩
      let φ : ℝ → ℝ := fun u => b - Real.exp (-u)
      refine ⟨φ, contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg), ?_, ?_,
        ⟨fun h => (h hba).elim, fun _ => ?_⟩,
        ⟨fun _ => ?_, fun h => (hbb h).elim⟩⟩
      · rw [hJ_eq]
        ext y
        simp only [Set.mem_range, Set.mem_Iio]
        refine ⟨by rintro ⟨u, rfl⟩; linarith [Real.exp_pos (-u)],
          fun hy => ⟨- Real.log (b - y), ?_⟩⟩
        dsimp [φ]; rw [neg_neg, Real.exp_log (sub_pos.mpr hy)]; ring
      · intro u
        have hd1 : HasDerivAt (fun x : ℝ => -x) (-1 : ℝ) u := (hasDerivAt_id u).neg
        have hd : HasDerivAt φ (0 - Real.exp (-u) * (-1)) u :=
          (hasDerivAt_const u b).sub ((Real.hasDerivAt_exp (-u)).comp u hd1)
        rw [hd.deriv]
        linarith [Real.exp_pos (-u)]
      · change Tendsto φ atTop (nhds b)
        have ht : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa [φ] using (tendsto_const_nhds (x := b)).sub ht
      · have ht1 : Tendsto (fun u : ℝ => Real.exp (-u)) atBot atTop :=
          Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
        have ht2 : Tendsto (fun u : ℝ => - Real.exp (-u)) atBot atBot :=
          tendsto_neg_atTop_atBot.comp ht1
        simpa [φ, sub_eq_add_neg] using Filter.tendsto_atBot_add_const_left atBot b ht2
    · have hJ_eq : J = Set.univ := by
        ext t
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · exact hunb_below hbb t hlt
        · exact h0
        · exact hunb_above hba t hgt
      refine ⟨id, contDiff_id, by simp [hJ_eq], fun u => by simp,
        ⟨fun _ => tendsto_id, fun h => (hba h).elim⟩,
        ⟨fun _ => tendsto_id, fun h => (hbb h).elim⟩⟩

/-- Along `V_norm = normalizedTimeVec4 g4 τ`, every maximal trajectory `c_p` satisfies
`τ(c_p(t)) = τ(p) + t` on `odeMaxDomain4 V_norm U p`, is future- and past-inextendible in `U`, and
therefore intersects any Cauchy hypersurface `SigmaSlice = {q ∈ U | τ q = 0}` at `t = -τ(p) ∈ J_p`. -/
lemma mem_odeMaxDomain_neg_tau_and_hit_slice
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {SigmaSlice : Set SpacetimePt4}
    (hzero_set : {q ∈ U | τ q = 0} = SigmaSlice)
    (hcauchy : IsCauchyHypersurface4 g4 U
      (fun p μ => - ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) SigmaSlice)
    {p : SpacetimePt4} (hp : p ∈ U) :
    let V_norm := normalizedTimeVec4 g4 τ
    (- τ p) ∈ odeMaxDomain4 V_norm U p ∧
    odeMaxTraj4 V_norm U p (- τ p) ∈ SigmaSlice ∧
    (∀ t ∈ odeMaxDomain4 V_norm U p, τ (odeMaxTraj4 V_norm U p t) = τ p + t) := by
  intro V_norm
  obtain ⟨hV_cd2, hV_dτ, _, hV_norm, hV_fut⟩ :=
    normalizedTimeVec4_props hU hg4 hlor hτ_cd htimelike
  have hV_cd1 : ContDiffOn ℝ 1 V_norm U := hV_cd2.of_le (by decide)
  obtain ⟨hJ_open, h0_J, hJ_conv, hc0, hc_deriv, hc_sub⟩ := odeMaxTraj4_props hU hV_cd1 hp
  let J : Set ℝ := odeMaxDomain4 V_norm U p
  let c : ℝ → SpacetimePt4 := odeMaxTraj4 V_norm U p
  have hτ_along : ∀ t ∈ J, τ (c t) = τ p + t := by
    intro t ht
    let g_fn : ℝ → ℝ := fun s => τ (c s) - (τ p + s)
    let A : ℝ := min 0 t
    let B : ℝ := max 0 t
    have hA_J : A ∈ J := by
      dsimp only [A, J] at *
      rcases min_cases 0 t with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
    have hB_J : B ∈ J := by
      dsimp only [B, J] at *
      rcases max_cases 0 t with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
    have hAB_sub : Icc A B ⊆ J := hJ_conv.ordConnected.out hA_J hB_J
    have hg_d : ∀ s ∈ Icc A B, HasDerivAt g_fn 0 s := by
      intro s hs
      have hsJ : s ∈ J := hAB_sub hs
      obtain ⟨hcs_U, hcs_d⟩ := hc_deriv s hsJ
      have hτ_diff : DifferentiableAt ℝ τ (c s) :=
        differentiableAt_of_contDiffOn hU (by decide) hτ_cd hcs_U
      have hdecomp : fderiv ℝ τ (c s) (V_norm (c s)) =
          ∑ α : Fin 4, V_norm (c s) α * pderivE4 α τ (c s) := by
        have hv_eq : V_norm (c s) = ∑ α : Fin 4, (V_norm (c s) α) • basisE4 α := by
          ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
        conv_lhs => rw [hv_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul]; rfl
      have hd_τc : HasDerivAt (fun r => τ (c r)) 1 s := by
        have h1 : HasDerivAt (τ ∘ c) (fderiv ℝ τ (c s) (V_norm (c s))) s :=
          hτ_diff.hasFDerivAt.comp_hasDerivAt s hcs_d
        rw [hdecomp] at h1
        have hsum1 : (∑ α : Fin 4, V_norm (c s) α * pderivE4 α τ (c s)) = 1 := by
          simpa [mul_comm] using hV_dτ (c s) hcs_U
        exact h1.congr_deriv hsum1
      have hd_lin : HasDerivAt (fun r : ℝ => τ p + r) 1 s :=
        ((hasDerivAt_const s (τ p)).fun_add (hasDerivAt_id s)).congr_deriv (zero_add 1)
      simpa [g_fn] using hd_τc.fun_sub hd_lin
    have hg_const : ∀ s ∈ Icc A B, g_fn s = g_fn A := by
      have hg_cont : ContinuousOn g_fn (Icc A B) :=
        fun s hs => (hg_d s hs).continuousAt.continuousWithinAt
      intro s hs
      by_cases hAs : A < s
      · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g_fn hAs
          (hg_cont.mono (Icc_subset_Icc_right hs.2))
          (fun r hr => (hg_d r ⟨le_of_lt hr.1, le_trans (le_of_lt hr.2) hs.2⟩).differentiableAt.differentiableWithinAt)
        have hd0 : deriv g_fn ξ = 0 :=
          (hg_d ξ ⟨le_of_lt hξ.1, le_trans (le_of_lt hξ.2) hs.2⟩).deriv
        have hnum0 : g_fn s - g_fn A = 0 :=
          (div_eq_zero_iff.mp (hslope.symm.trans hd0)).resolve_right (ne_of_gt (sub_pos.mpr hAs))
        exact sub_eq_zero.mp hnum0
      · have hse : s = A := le_antisymm (le_of_not_gt hAs) hs.1
        rw [hse]
    have h0_eq : g_fn 0 = 0 := by dsimp [g_fn, c]; rw [hc0]; ring
    have ht_eq : g_fn t = g_fn 0 :=
      (hg_const t ⟨min_le_right 0 t, le_max_right 0 t⟩).trans
        (hg_const 0 ⟨min_le_left 0 t, le_max_left 0 t⟩).symm
    rw [h0_eq] at ht_eq
    dsimp [g_fn] at ht_eq
    linarith
  obtain ⟨φ, hφ_cd2, hφ_range, hφ_deriv_pos, hφ_top, hφ_bot⟩ :=
    exists_smooth_reparam_open_convex4 hJ_open h0_J hJ_conv
  have hφ_in_J : ∀ u : ℝ, φ u ∈ J := fun u => by
    change φ u ∈ odeMaxDomain4 V_norm U p
    rw [← hφ_range]
    exact Set.mem_range_self u
  let γ : ℝ → SpacetimePt4 := fun u => c (φ u)
  have hc_cd2 : ContDiffOn ℝ 2 c J := contDiffOn_two_odeMaxTraj4 hU hV_cd2 hp
  have hγ_cd1 : ContDiff ℝ 1 γ :=
    (hc_cd2.of_le (by decide)).comp_contDiff (hφ_cd2.of_le (by decide)) hφ_in_J
  have hγ_deriv : ∀ u : ℝ, ∀ α : Fin 4,
      deriv (fun r => γ r α) u = deriv φ u * V_norm (γ u) α := by
    intro u α
    have hφ_d : HasDerivAt φ (deriv φ u) u :=
      (hφ_cd2.differentiable (by decide) u).hasDerivAt
    have hc_d : HasDerivAt c (V_norm (c (φ u))) (φ u) := (hc_deriv (φ u) (hφ_in_J u)).2
    have hγ_d : HasDerivAt γ (deriv φ u • V_norm (γ u)) u := hc_d.scomp u hφ_d
    have hcoord : HasDerivAt (fun r => γ r α) ((deriv φ u • V_norm (γ u)) α) u :=
      (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hγ_d
    simpa [PiLp.smul_apply, smul_eq_mul] using hcoord.deriv
  have hγ_inext_top : ¬ ∃ q ∈ U, Tendsto γ atTop (nhds q) := by
    rintro ⟨q, hqU, hγ_tend⟩
    have hτ_tend : Tendsto (fun u => τ (γ u)) atTop (nhds (τ q)) :=
      (hτ_cd.continuousOn.continuousAt (hU.mem_nhds hqU)).tendsto.comp hγ_tend
    have hτ_eq : (fun u => τ (γ u)) = fun u => τ p + φ u :=
      funext fun u => hτ_along (φ u) (hφ_in_J u)
    rw [hτ_eq] at hτ_tend
    have hφ_fin : Tendsto φ atTop (nhds (τ q - τ p)) := by
      simpa using hτ_tend.sub_const (τ p)
    by_cases hba : BddAbove J
    · have hb_eq : sSup J = τ q - τ p := tendsto_nhds_unique (hφ_top.2 hba) hφ_fin
      let b : ℝ := sSup J
      have hφ_b : Tendsto φ atTop (nhds b) := hφ_top.2 hba
      obtain ⟨ε, r, hε_pos, hr_pos, _, hloc⟩ := exists_local_ode_in_open4 hU hV_cd1 hqU
      have hev1 : ∀ᶠ u in atTop, b - ε / 2 < φ u :=
        hφ_b.eventually ((isOpen_lt' (b - ε / 2)).mem_nhds (by dsimp [b]; linarith))
      have hev2 : ∀ᶠ u in atTop, γ u ∈ Metric.closedBall q r :=
        hγ_tend.eventually (Metric.closedBall_mem_nhds q hr_pos)
      obtain ⟨u₁, hu₁_gt, hu₁_ball⟩ := (hev1.and hev2).exists
      let t₁ : ℝ := φ u₁
      have ht₁_J : t₁ ∈ J := hφ_in_J u₁
      rcases ht₁_J with ⟨a₀, b₀, γ₀, hsol₀, ht₁_in⟩
      have hγ₀_t₁ : γ₀ t₁ = γ u₁ := ((hc_sub hsol₀).2 t₁ ht₁_in).symm
      obtain ⟨η, hη_t₁, hη_U, hη_d⟩ := hloc t₁ (γ₀ t₁) (by rwa [hγ₀_t₁])
      let δ₀ : ℝ := min (t₁ - a₀) (min (b₀ - t₁) ε)
      have hδ₀_pos : 0 < δ₀ :=
        lt_min (sub_pos.mpr ht₁_in.1) (lt_min (sub_pos.mpr ht₁_in.2) hε_pos)
      have hagree : ∀ s ∈ Icc (t₁ - δ₀ / 2) (t₁ + δ₀ / 2), γ₀ s = η s := by
        have hsub₀ : Icc (t₁ - δ₀ / 2) (t₁ + δ₀ / 2) ⊆ Ioo a₀ b₀ := fun s hs =>
          ⟨by have : δ₀ ≤ t₁ - a₀ := min_le_left _ _; linarith [hs.1],
           by have : δ₀ ≤ b₀ - t₁ := le_trans (min_le_right _ _) (min_le_left _ _); linarith [hs.2]⟩
        have hsubη : Icc (t₁ - δ₀ / 2) (t₁ + δ₀ / 2) ⊆ Icc (t₁ - ε) (t₁ + ε) := fun s hs =>
          ⟨by have : δ₀ ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _); linarith [hs.1],
           by have : δ₀ ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _); linarith [hs.2]⟩
        exact ode_unique_on_Icc4 hU hV_cd1 (t₀ := t₁) ⟨by linarith, by linarith⟩
          (fun s hs => (hsol₀.2.2.2 s (hsub₀ hs)).2.hasDerivWithinAt)
          (fun s hs => (hsol₀.2.2.2 s (hsub₀ hs)).1)
          (fun s hs => (hη_d s (hsubη hs)).mono hsubη)
          (fun s hs => hη_U s (hsubη hs))
          hη_t₁.symm
      let γ_ext : ℝ → SpacetimePt4 := fun s => if s ≤ t₁ then γ₀ s else η s
      have h0_le_b₀ : 0 < t₁ + ε := by
        by_cases ht₁_nn : 0 ≤ t₁
        · linarith
        · have : 0 < b₀ := hsol₀.2.1
          -- wait: could `t₁ + ε ≤ 0` if `b ≤ 0`? No, `0 ∈ J` and `J` is open, so `0 < sSup J = b < t₁ + ε / 2 < t₁ + ε`!
          have hb_pos : 0 < b := by
            obtain ⟨δ_J, hδ_J_pos, hδ_J_sub⟩ := Metric.isOpen_iff.mp hJ_open 0 h0_J
            have hp_J : δ_J / 2 ∈ J := by
              apply hδ_J_sub; rw [Metric.mem_ball, Real.dist_eq]
              simp [abs_of_pos (half_pos hδ_J_pos)]; linarith
            exact lt_of_lt_of_le (half_pos hδ_J_pos) (le_csSup hba hp_J)
          linarith
      have hsol_ext : OdeSolOn4 V_norm U p a₀ (t₁ + ε) γ_ext := by
        refine ⟨hsol₀.1, h0_le_b₀, ?_, fun s hs => ?_⟩
        · by_cases h0_le : (0 : ℝ) ≤ t₁
          · simp [γ_ext, h0_le, hsol₀.2.2.1]
          · have h0_gt : t₁ < 0 := lt_of_not_ge h0_le
            have hb_pos : 0 < b := by
              obtain ⟨δ_J, hδ_J_pos, hδ_J_sub⟩ := Metric.isOpen_iff.mp hJ_open 0 h0_J
              have hp_J : δ_J / 2 ∈ J := by
                apply hδ_J_sub; rw [Metric.mem_ball, Real.dist_eq]
                simp [abs_of_pos (half_pos hδ_J_pos)]; linarith
              exact lt_of_lt_of_le (half_pos hδ_J_pos) (le_csSup hba hp_J)
            have h0_in_η : (0 : ℝ) ∈ Icc (t₁ - ε) (t₁ + ε) := ⟨by linarith, by linarith⟩
            have h0_in_0 : (0 : ℝ) ∈ Ioo a₀ b₀ := ⟨hsol₀.1, hsol₀.2.1⟩
            have hagree0 : γ₀ 0 = η 0 :=
              ode_unique_on_Icc4 hU hV_cd1 (A := t₁) (B := 0) (t₀ := t₁) ⟨le_rfl, le_of_lt h0_gt⟩
                (fun r hr => (hsol₀.2.2.2 r ⟨lt_of_lt_of_le ht₁_in.1 hr.1, lt_of_le_of_lt hr.2 hsol₀.2.1⟩).2.hasDerivWithinAt)
                (fun r hr => (hsol₀.2.2.2 r ⟨lt_of_lt_of_le ht₁_in.1 hr.1, lt_of_le_of_lt hr.2 hsol₀.2.1⟩).1)
                (fun r hr => (hη_d r ⟨by linarith [hr.1], by linarith [hr.2]⟩).mono
                  (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩))
                (fun r hr => hη_U r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
                hη_t₁.symm 0 ⟨le_of_lt h0_gt, le_rfl⟩
            simp [γ_ext, h0_le, ← hagree0, hsol₀.2.2.1]
        · rcases lt_trichotomy s t₁ with hlt | rfl | hgt
          · have hs₀ : s ∈ Ioo a₀ b₀ := ⟨hs.1, lt_trans hlt ht₁_in.2⟩
            have hev : γ_ext =ᶠ[nhds s] γ₀ := by
              filter_upwards [(isOpen_gt' t₁).mem_nhds hlt] with z hz
              simp [γ_ext, le_of_lt hz]
            have hval : γ_ext s = γ₀ s :=
              ite_eq_left_iff.mpr fun hnot => (hnot (le_of_lt hlt)).elim
            rw [hval]
            exact ⟨(hsol₀.2.2.2 s hs₀).1, (hsol₀.2.2.2 s hs₀).2.congr_of_eventuallyEq hev⟩
          · have hev : γ_ext =ᶠ[nhds t₁] γ₀ := by
              filter_upwards [Ioo_mem_nhds (by linarith : t₁ - δ₀ / 2 < t₁) (by linarith : t₁ < t₁ + δ₀ / 2)]
                with z hz
              dsimp [γ_ext]
              split_ifs with hle
              · rfl
              · exact (hagree z (Ioo_subset_Icc_self hz)).symm
            have hval : γ_ext t₁ = γ₀ t₁ := by dsimp [γ_ext]; simp
            rw [hval]
            exact ⟨(hsol₀.2.2.2 t₁ ht₁_in).1, (hsol₀.2.2.2 t₁ ht₁_in).2.congr_of_eventuallyEq hev⟩
          · have hsη : s ∈ Icc (t₁ - ε) (t₁ + ε) := ⟨by linarith, le_of_lt hs.2⟩
            have hev : γ_ext =ᶠ[nhds s] η := by
              filter_upwards [(isOpen_lt' t₁).mem_nhds hgt] with z hz
              simp [γ_ext, not_le.mpr hz]
            have hval : γ_ext s = η s :=
              ite_eq_right_iff.mpr fun hle => (not_le.mpr hgt hle).elim
            rw [hval]
            have hdη : HasDerivAt η (V_norm (η s)) s :=
              (hη_d s hsη).hasDerivAt (Icc_mem_nhds (by linarith) hs.2)
            exact ⟨hη_U s hsη, hdη.congr_of_eventuallyEq hev⟩
      have hmem_new : t₁ + ε / 2 ∈ J :=
        (hc_sub hsol_ext).1 ⟨lt_trans ht₁_in.1 (by linarith), by linarith⟩
      have hle_b : t₁ + ε / 2 ≤ b := le_csSup hba hmem_new
      have hgt_b : b - ε / 2 < t₁ := hu₁_gt
      linarith
    · have hunb := hφ_top.1 hba
      have hge := hunb.eventually (eventually_ge_atTop (τ q - τ p + 1))
      have hlt := hφ_fin.eventually
        ((isOpen_gt' (τ q - τ p + 1)).mem_nhds (show τ q - τ p < τ q - τ p + 1 by linarith))
      obtain ⟨u, hu1, hu2⟩ := (hge.and hlt).exists
      change φ u < τ q - τ p + 1 at hu2
      linarith
  have hγ_inext_bot : ¬ ∃ q ∈ U, Tendsto γ atBot (nhds q) := by
    rintro ⟨q, hqU, hγ_tend⟩
    have hτ_tend : Tendsto (fun u => τ (γ u)) atBot (nhds (τ q)) :=
      (hτ_cd.continuousOn.continuousAt (hU.mem_nhds hqU)).tendsto.comp hγ_tend
    have hτ_eq : (fun u => τ (γ u)) = fun u => τ p + φ u :=
      funext fun u => hτ_along (φ u) (hφ_in_J u)
    rw [hτ_eq] at hτ_tend
    have hφ_fin : Tendsto φ atBot (nhds (τ q - τ p)) := by
      simpa using hτ_tend.sub_const (τ p)
    by_cases hbb : BddBelow J
    · let a : ℝ := sInf J
      have hφ_a : Tendsto φ atBot (nhds a) := hφ_bot.2 hbb
      obtain ⟨ε, r, hε_pos, hr_pos, _, hloc⟩ := exists_local_ode_in_open4 hU hV_cd1 hqU
      have hev1 : ∀ᶠ u in atBot, φ u < a + ε / 2 :=
        hφ_a.eventually ((isOpen_gt' (a + ε / 2)).mem_nhds (by dsimp [a]; linarith))
      have hev2 : ∀ᶠ u in atBot, γ u ∈ Metric.closedBall q r :=
        hγ_tend.eventually (Metric.closedBall_mem_nhds q hr_pos)
      obtain ⟨u₁, hu₁_lt, hu₁_ball⟩ := (hev1.and hev2).exists
      let t₁ : ℝ := φ u₁
      have ht₁_J : t₁ ∈ J := hφ_in_J u₁
      rcases ht₁_J with ⟨a₀, b₀, γ₀, hsol₀, ht₁_in⟩
      have hγ₀_t₁ : γ₀ t₁ = γ u₁ := ((hc_sub hsol₀).2 t₁ ht₁_in).symm
      obtain ⟨η, hη_t₁, hη_U, hη_d⟩ := hloc t₁ (γ₀ t₁) (by rwa [hγ₀_t₁])
      let δ₀ : ℝ := min (t₁ - a₀) (min (b₀ - t₁) ε)
      have hδ₀_pos : 0 < δ₀ :=
        lt_min (sub_pos.mpr ht₁_in.1) (lt_min (sub_pos.mpr ht₁_in.2) hε_pos)
      have hagree : ∀ s ∈ Icc (t₁ - δ₀ / 2) (t₁ + δ₀ / 2), γ₀ s = η s := by
        have hsub₀ : Icc (t₁ - δ₀ / 2) (t₁ + δ₀ / 2) ⊆ Ioo a₀ b₀ := fun s hs =>
          ⟨by have : δ₀ ≤ t₁ - a₀ := min_le_left _ _; linarith [hs.1],
           by have : δ₀ ≤ b₀ - t₁ := le_trans (min_le_right _ _) (min_le_left _ _); linarith [hs.2]⟩
        have hsubη : Icc (t₁ - δ₀ / 2) (t₁ + δ₀ / 2) ⊆ Icc (t₁ - ε) (t₁ + ε) := fun s hs =>
          ⟨by have : δ₀ ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _); linarith [hs.1],
           by have : δ₀ ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _); linarith [hs.2]⟩
        exact ode_unique_on_Icc4 hU hV_cd1 (t₀ := t₁) ⟨by linarith, by linarith⟩
          (fun s hs => (hsol₀.2.2.2 s (hsub₀ hs)).2.hasDerivWithinAt)
          (fun s hs => (hsol₀.2.2.2 s (hsub₀ hs)).1)
          (fun s hs => (hη_d s (hsubη hs)).mono hsubη)
          (fun s hs => hη_U s (hsubη hs))
          hη_t₁.symm
      let γ_ext : ℝ → SpacetimePt4 := fun s => if s < t₁ then η s else γ₀ s
      have ha_neg : a < 0 := by
        obtain ⟨δ_J, hδ_J_pos, hδ_J_sub⟩ := Metric.isOpen_iff.mp hJ_open 0 h0_J
        have hm_J : - (δ_J / 2) ∈ J := by
          apply hδ_J_sub; rw [Metric.mem_ball, Real.dist_eq]
          simp [abs_of_pos (half_pos hδ_J_pos)]; linarith
        exact lt_of_le_of_lt (csInf_le hbb hm_J) (by linarith)
      have ha_ext_neg : t₁ - ε < 0 := by linarith
      have hsol_ext : OdeSolOn4 V_norm U p (t₁ - ε) b₀ γ_ext := by
        refine ⟨ha_ext_neg, hsol₀.2.1, ?_, fun s hs => ?_⟩
        · by_cases h0_lt : (0 : ℝ) < t₁
          · have h0_in_η : (0 : ℝ) ∈ Icc (t₁ - ε) (t₁ + ε) := ⟨by linarith, by linarith⟩
            have hagree0 : γ₀ 0 = η 0 :=
              ode_unique_on_Icc4 hU hV_cd1 (A := 0) (B := t₁) (t₀ := t₁) ⟨le_of_lt h0_lt, le_rfl⟩
                (fun r hr => (hsol₀.2.2.2 r ⟨lt_of_lt_of_le hsol₀.1 hr.1, lt_of_le_of_lt hr.2 ht₁_in.2⟩).2.hasDerivWithinAt)
                (fun r hr => (hsol₀.2.2.2 r ⟨lt_of_lt_of_le hsol₀.1 hr.1, lt_of_le_of_lt hr.2 ht₁_in.2⟩).1)
                (fun r hr => (hη_d r ⟨by linarith [hr.1], by linarith [hr.2]⟩).mono
                  (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩))
                (fun r hr => hη_U r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
                hη_t₁.symm 0 ⟨le_rfl, le_of_lt h0_lt⟩
            simp [γ_ext, h0_lt, ← hagree0, hsol₀.2.2.1]
          · simp [γ_ext, h0_lt, hsol₀.2.2.1]
        · rcases lt_trichotomy s t₁ with hlt | rfl | hgt
          · have hsη : s ∈ Icc (t₁ - ε) (t₁ + ε) := ⟨le_of_lt hs.1, by linarith⟩
            have hev : γ_ext =ᶠ[nhds s] η := by
              filter_upwards [(isOpen_gt' t₁).mem_nhds hlt] with z hz
              simp [γ_ext, hz]
            have hval : γ_ext s = η s :=
              ite_eq_left_iff.mpr fun hnot => (hnot hlt).elim
            rw [hval]
            have hdη : HasDerivAt η (V_norm (η s)) s :=
              (hη_d s hsη).hasDerivAt (Icc_mem_nhds hs.1 (by linarith))
            exact ⟨hη_U s hsη, hdη.congr_of_eventuallyEq hev⟩
          · have hev : γ_ext =ᶠ[nhds t₁] γ₀ := by
              filter_upwards [Ioo_mem_nhds (by linarith : t₁ - δ₀ / 2 < t₁) (by linarith : t₁ < t₁ + δ₀ / 2)]
                with z hz
              dsimp [γ_ext]
              split_ifs with hlt
              · exact (hagree z (Ioo_subset_Icc_self hz)).symm
              · rfl
            have hval : γ_ext t₁ = γ₀ t₁ := by dsimp [γ_ext]; simp
            rw [hval]
            exact ⟨(hsol₀.2.2.2 t₁ ht₁_in).1, (hsol₀.2.2.2 t₁ ht₁_in).2.congr_of_eventuallyEq hev⟩
          · have hs₀ : s ∈ Ioo a₀ b₀ := ⟨lt_trans ht₁_in.1 hgt, hs.2⟩
            have hev : γ_ext =ᶠ[nhds s] γ₀ := by
              filter_upwards [(isOpen_lt' t₁).mem_nhds hgt] with z hz
              simp [γ_ext, not_lt.mpr (le_of_lt hz)]
            have hval : γ_ext s = γ₀ s :=
              ite_eq_right_iff.mpr fun hlt => (not_lt.mpr (le_of_lt hgt) hlt).elim
            rw [hval]
            exact ⟨(hsol₀.2.2.2 s hs₀).1, (hsol₀.2.2.2 s hs₀).2.congr_of_eventuallyEq hev⟩
      have hmem_new : t₁ - ε / 2 ∈ J :=
        (hc_sub hsol_ext).1 ⟨by linarith, lt_trans (by linarith) ht₁_in.2⟩
      have hge_a : a ≤ t₁ - ε / 2 := csInf_le hbb hmem_new
      have hlt_a : t₁ < a + ε / 2 := hu₁_lt
      linarith
    · have hunb := hφ_bot.1 hbb
      have hle := hunb.eventually (eventually_le_atBot (τ q - τ p - 1))
      have hgt := hφ_fin.eventually
        ((isOpen_lt' (τ q - τ p - 1)).mem_nhds (show τ q - τ p - 1 < τ q - τ p by linarith))
      obtain ⟨u, hu1, hu2⟩ := (hle.and hgt).exists
      change τ q - τ p - 1 < φ u at hu2
      linarith
  have hγ_inext : IsInextendibleCausalCurve4 g4 U
      (fun q μ => - ∑ ν : Fin 4, (g4 q)⁻¹ μ ν * pderivE4 ν τ q) γ := by
    refine
      { mapsTo := fun u => (hc_deriv (φ u) (hφ_in_J u)).1
        contDiff := hγ_cd1
        future_directed := fun u => ?_
        causal := fun u => ?_
        future_inextendible := hγ_inext_top
        past_inextendible := hγ_inext_bot }
    · have hgu_U : γ u ∈ U := (hc_deriv (φ u) (hφ_in_J u)).1
      simp_rw [hγ_deriv u]
      have h1 :
          dotProduct (fun α => deriv φ u * V_norm (γ u) α)
            ((g4 (γ u)).mulVec (fun μ => - ∑ ν : Fin 4, (g4 (γ u))⁻¹ μ ν * pderivE4 ν τ (γ u))) =
          deriv φ u * dotProduct (fun α => V_norm (γ u) α)
            ((g4 (γ u)).mulVec (fun μ => - ∑ ν : Fin 4, (g4 (γ u))⁻¹ μ ν * pderivE4 ν τ (γ u))) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [h1, hV_fut (γ u) hgu_U]
      linarith [hφ_deriv_pos u]
    · have hgu_U : γ u ∈ U := (hc_deriv (φ u) (hφ_in_J u)).1
      simp_rw [hγ_deriv u]
      have h1 :
          dotProduct (fun α => deriv φ u * V_norm (γ u) α)
            ((g4 (γ u)).mulVec (fun α => deriv φ u * V_norm (γ u) α)) =
          (deriv φ u) ^ 2 * dotProduct (fun α => V_norm (γ u) α)
            ((g4 (γ u)).mulVec (fun α => V_norm (γ u) α)) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [h1, hV_norm (γ u) hgu_U]
      have hneg : - 1 / (timeGradNorm4 g4 τ (γ u)) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
  obtain ⟨u₀, hu₀_mem, _⟩ := hcauchy.2 γ hγ_inext
  have ht₀_J : φ u₀ ∈ J := hφ_in_J u₀
  have hcz : c (φ u₀) ∈ {q ∈ U | τ q = 0} := hzero_set.symm ▸ hu₀_mem
  have hτ0 : τ (c (φ u₀)) = 0 := hcz.2
  have hφ_eq : φ u₀ = - τ p := by linarith [hτ_along (φ u₀) ht₀_J]
  have hc_mem : odeMaxTraj4 V_norm U p (- τ p) ∈ SigmaSlice := by
    change c (- τ p) ∈ SigmaSlice
    rw [← hφ_eq]
    exact hu₀_mem
  rw [hφ_eq] at ht₀_J
  exact ⟨ht₀_J, hc_mem, hτ_along⟩


/-! #### Section 2.2B: Smooth curve concatenation, widened diamond compactness, and global flatness -/

/-- Smooth `C¹` concatenation `Γ : [0, 1] → ℝ^{1+3}` of two `C¹` curves `γ₁, γ₂ : [0, 1] → U`
meeting at `γ₁ 1 = q₀ = γ₂ 0`, preserving `ε`-widened future causality (`ε ≥ 0`, including `ε = 0`
for genuine causal curves). -/
def smoothConcatCurves4 (γ₁ γ₂ : ℝ → SpacetimePt4) (q₀ : SpacetimePt4) (u : ℝ) :
    SpacetimePt4 :=
  γ₁ (Real.smoothTransition (2 * u)) + γ₂ (Real.smoothTransition (2 * u - 1)) - q₀

lemma smoothConcatCurves4_props
    {g4 : Sym2Field4} {U : Set SpacetimePt4} {τ : SpacetimePt4 → ℝ}
    {γ₁ γ₂ : ℝ → SpacetimePt4} {q₀ : SpacetimePt4} {ε : ℝ}
    (hγ₁_cd : ContDiffOn ℝ 1 γ₁ (Icc (0 : ℝ) 1))
    (hγ₂_cd : ContDiffOn ℝ 1 γ₂ (Icc (0 : ℝ) 1))
    (hγ₁_U : MapsTo γ₁ (Icc (0 : ℝ) 1) U)
    (hγ₂_U : MapsTo γ₂ (Icc (0 : ℝ) 1) U)
    (hjoin₁ : γ₁ 1 = q₀) (hjoin₂ : γ₂ 0 = q₀)
    (hγ₁_fut : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ₁ s) * derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) s)
    (hγ₂_fut : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ₂ s) * derivWithin (fun r => γ₂ r α) (Icc (0 : ℝ) 1) s)
    (hγ₁_wide : ∀ s ∈ Icc (0 : ℝ) 1,
      dotProduct (fun α => derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) s)
        ((g4 (γ₁ s)).mulVec (fun α => derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) s)) ≤
      ε ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ₁ s) * derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) s) ^ 2)
    (hγ₂_wide : ∀ s ∈ Icc (0 : ℝ) 1,
      dotProduct (fun α => derivWithin (fun r => γ₂ r α) (Icc (0 : ℝ) 1) s)
        ((g4 (γ₂ s)).mulVec (fun α => derivWithin (fun r => γ₂ r α) (Icc (0 : ℝ) 1) s)) ≤
      ε ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ₂ s) * derivWithin (fun r => γ₂ r α) (Icc (0 : ℝ) 1) s) ^ 2) :
    let Γ := smoothConcatCurves4 γ₁ γ₂ q₀
    Γ 0 = γ₁ 0 ∧
    Γ (1 / 2) = q₀ ∧
    Γ 1 = γ₂ 1 ∧
    ContDiffOn ℝ 1 Γ (Icc (0 : ℝ) 1) ∧
    MapsTo Γ (Icc (0 : ℝ) 1) U ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ ∑ α : Fin 4, pderivE4 α τ (Γ u) * derivWithin (fun r => Γ r α) (Icc (0 : ℝ) 1) u) ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      dotProduct (fun α => derivWithin (fun r => Γ r α) (Icc (0 : ℝ) 1) u)
        ((g4 (Γ u)).mulVec (fun α => derivWithin (fun r => Γ r α) (Icc (0 : ℝ) 1) u)) ≤
      ε ^ 2 * (∑ α : Fin 4, pderivE4 α τ (Γ u) * derivWithin (fun r => Γ r α) (Icc (0 : ℝ) 1) u) ^ 2) := by
  intro Γ
  let φ₁ : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
  let φ₂ : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  have hφ₁_cd : ContDiff ℝ 1 φ₁ :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
      (contDiff_const.mul contDiff_id)).of_le (by simp)
  have hφ₂_cd : ContDiff ℝ 1 φ₂ :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).of_le (by simp)
  have hφ₁_mem : ∀ u : ℝ, φ₁ u ∈ Icc (0 : ℝ) 1 :=
    fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hφ₂_mem : ∀ u : ℝ, φ₂ u ∈ Icc (0 : ℝ) 1 :=
    fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hΓ0 : Γ 0 = γ₁ 0 := by
    dsimp [Γ, smoothConcatCurves4]
    norm_num [Real.smoothTransition.zero_of_nonpos, hjoin₂]
  have hΓ_half : Γ (1 / 2) = q₀ := by
    dsimp [Γ, smoothConcatCurves4]
    norm_num [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le, hjoin₁, hjoin₂]
  have hΓ1 : Γ 1 = γ₂ 1 := by
    dsimp [Γ, smoothConcatCurves4]
    simp [Real.smoothTransition.one_of_one_le, hjoin₁]
    norm_num [Real.smoothTransition.one_of_one_le]
  have hΓ_cd : ContDiffOn ℝ 1 Γ (Icc (0 : ℝ) 1) :=
    ((hγ₁_cd.comp hφ₁_cd.contDiffOn fun u _ => hφ₁_mem u).add
     (hγ₂_cd.comp hφ₂_cd.contDiffOn fun u _ => hφ₂_mem u)).sub contDiffOn_const
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hΓ_U : MapsTo Γ (Icc (0 : ℝ) 1) U := by
    intro u hu
    by_cases hle : u ≤ 1 / 2
    · have h20 : φ₂ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have heq : Γ u = γ₁ (φ₁ u) := by
        change γ₁ (φ₁ u) + γ₂ (φ₂ u) - q₀ = γ₁ (φ₁ u)
        rw [h20, hjoin₂, add_sub_cancel_right]
      rw [heq]; exact hγ₁_U (hφ₁_mem u)
    · have h11 : φ₁ u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have heq : Γ u = γ₂ (φ₂ u) := by
        change γ₁ (φ₁ u) + γ₂ (φ₂ u) - q₀ = γ₂ (φ₂ u)
        rw [h11, hjoin₁, add_comm, add_sub_cancel_right]
      rw [heq]; exact hγ₂_U (hφ₂_mem u)
  have hst_deriv0 : deriv Real.smoothTransition 0 = 0 := by
    have hcont : Continuous (deriv Real.smoothTransition) := by
      have hc2 : ContDiff ℝ ((1 : ℕ) + 1) Real.smoothTransition :=
        (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).of_le (by simp)
      exact (contDiff_succ_iff_deriv.mp hc2).2.2.continuous
    have htend : Tendsto (deriv Real.smoothTransition) (𝓝[<] (0 : ℝ)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
      have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const]
    have htend2 : Tendsto (deriv Real.smoothTransition) (𝓝[<] (0 : ℝ))
        (nhds (deriv Real.smoothTransition 0)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have : NeBot (𝓝[<] (0 : ℝ)) := nhdsWithin_Iio_neBot (le_refl (0 : ℝ))
    exact tendsto_nhds_unique htend2 htend
  have hst_deriv1 : deriv Real.smoothTransition 1 = 0 := by
    have hcont : Continuous (deriv Real.smoothTransition) := by
      have hc2 : ContDiff ℝ ((1 : ℕ) + 1) Real.smoothTransition :=
        (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).of_le (by simp)
      exact (contDiff_succ_iff_deriv.mp hc2).2.2.continuous
    have htend : Tendsto (deriv Real.smoothTransition) (𝓝[>] (1 : ℝ)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const]
    have htend2 : Tendsto (deriv Real.smoothTransition) (𝓝[>] (1 : ℝ))
        (nhds (deriv Real.smoothTransition 1)) :=
      (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have : NeBot (𝓝[>] (1 : ℝ)) := nhdsWithin_Ioi_neBot (le_refl (1 : ℝ))
    exact tendsto_nhds_unique htend2 htend
  have hφ₁_deriv : ∀ u : ℝ, deriv φ₁ u = 2 * deriv Real.smoothTransition (2 * u) := by
    intro u
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * u)) (2 * u) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u :=
      ((hasDerivAt_id u).const_mul 2).congr_deriv (mul_one 2)
    have h3 : deriv Real.smoothTransition (2 * u) * 2 = 2 * deriv Real.smoothTransition (2 * u) :=
      mul_comm _ _
    exact ((h1.comp u h2).congr_deriv h3).deriv
  have hφ₂_deriv : ∀ u : ℝ, deriv φ₂ u = 2 * deriv Real.smoothTransition (2 * u - 1) := by
    intro u
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * u - 1)) (2 * u - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 u :=
      (((hasDerivAt_id u).const_mul 2).fun_sub (hasDerivAt_const u (1 : ℝ))).congr_deriv (by ring)
    have h3 : deriv Real.smoothTransition (2 * u - 1) * 2 = 2 * deriv Real.smoothTransition (2 * u - 1) :=
      mul_comm _ _
    exact ((h1.comp u h2).congr_deriv h3).deriv
  have hΓ_deriv_coord : ∀ u ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
      derivWithin (fun r => Γ r α) (Icc 0 1) u =
        deriv φ₁ u * derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u) +
        deriv φ₂ u * derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u) := by
    intro u hu α
    have hγ₁_c : ContDiffOn ℝ 1 (fun r => γ₁ r α) (Icc 0 1) :=
      ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hγ₁_cd
    have hγ₂_c : ContDiffOn ℝ 1 (fun r => γ₂ r α) (Icc 0 1) :=
      ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hγ₂_cd
    have hd1 : HasDerivWithinAt (fun r => γ₁ (φ₁ r) α)
        (derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u) * deriv φ₁ u) (Icc 0 1) u :=
      ((hγ₁_c.differentiableOn one_ne_zero (φ₁ u) (hφ₁_mem u)).hasDerivWithinAt).comp u
        ((hφ₁_cd.differentiable one_ne_zero u).hasDerivAt.hasDerivWithinAt)
        (fun r _ => hφ₁_mem r)
    have hd2 : HasDerivWithinAt (fun r => γ₂ (φ₂ r) α)
        (derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u) * deriv φ₂ u) (Icc 0 1) u :=
      ((hγ₂_c.differentiableOn one_ne_zero (φ₂ u) (hφ₂_mem u)).hasDerivWithinAt).comp u
        ((hφ₂_cd.differentiable one_ne_zero u).hasDerivAt.hasDerivWithinAt)
        (fun r _ => hφ₂_mem r)
    have hd_all : HasDerivWithinAt (fun r => Γ r α)
        (deriv φ₁ u * derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u) +
         deriv φ₂ u * derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u)) (Icc 0 1) u :=
      ((hd1.fun_add hd2).fun_sub (hasDerivWithinAt_const u (Icc 0 1) (q₀ α))).congr_deriv (by ring)
    exact hd_all.derivWithin (hud u hu)
  have hbranch : ∀ u ∈ Icc (0 : ℝ) 1,
      (Γ u = γ₁ (φ₁ u) ∧ 0 ≤ deriv φ₁ u ∧
        ∀ α : Fin 4, derivWithin (fun r => Γ r α) (Icc 0 1) u =
          deriv φ₁ u * derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u)) ∨
      (Γ u = γ₂ (φ₂ u) ∧ 0 ≤ deriv φ₂ u ∧
        ∀ α : Fin 4, derivWithin (fun r => Γ r α) (Icc 0 1) u =
          deriv φ₂ u * derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u)) := by
    intro u hu
    by_cases hle : u ≤ 1 / 2
    · left
      have h20 : φ₂ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hd20 : deriv φ₂ u = 0 := by
        rw [hφ₂_deriv u]
        rcases lt_or_eq_of_le hle with hlt | rfl
        · have hev : Real.smoothTransition =ᶠ[nhds (2 * u - 1)] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds (show 2 * u - 1 < 0 by linarith)] with y hy
            exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
          rw [hev.deriv_eq, deriv_const, mul_zero]
        · rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by ring, hst_deriv0, mul_zero]
      refine ⟨?_, ?_, fun α => ?_⟩
      · change γ₁ (φ₁ u) + γ₂ (φ₂ u) - q₀ = γ₁ (φ₁ u); rw [h20, hjoin₂, add_sub_cancel_right]
      · rw [hφ₁_deriv u]; exact mul_nonneg zero_le_two Real.smoothTransition.monotone.deriv_nonneg
      · rw [hΓ_deriv_coord u hu α, hd20, zero_mul, add_zero]
    · right
      have hgt : 1 / 2 < u := lt_of_not_ge hle
      have h11 : φ₁ u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hd10 : deriv φ₁ u = 0 := by
        rw [hφ₁_deriv u]
        have hev : Real.smoothTransition =ᶠ[nhds (2 * u)] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds (show 1 < 2 * u by linarith)] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const, mul_zero]
      refine ⟨?_, ?_, fun α => ?_⟩
      · change γ₁ (φ₁ u) + γ₂ (φ₂ u) - q₀ = γ₂ (φ₂ u); rw [h11, hjoin₁, add_comm, add_sub_cancel_right]
      · rw [hφ₂_deriv u]; exact mul_nonneg zero_le_two Real.smoothTransition.monotone.deriv_nonneg
      · rw [hΓ_deriv_coord u hu α, hd10, zero_mul, zero_add]
  refine ⟨hΓ0, hΓ_half, hΓ1, hΓ_cd, hΓ_U, fun u hu => ?_, fun u hu => ?_⟩
  · rcases hbranch u hu with ⟨hΓ_eq, hd_nn, hderiv_eq⟩ | ⟨hΓ_eq, hd_nn, hderiv_eq⟩
    · simp_rw [hΓ_eq, hderiv_eq]
      have h1 :
          (∑ α : Fin 4, pderivE4 α τ (γ₁ (φ₁ u)) *
            (deriv φ₁ u * derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u))) =
          deriv φ₁ u * ∑ α : Fin 4, pderivE4 α τ (γ₁ (φ₁ u)) *
            derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]
      exact mul_nonneg hd_nn (hγ₁_fut (φ₁ u) (hφ₁_mem u))
    · simp_rw [hΓ_eq, hderiv_eq]
      have h1 :
          (∑ α : Fin 4, pderivE4 α τ (γ₂ (φ₂ u)) *
            (deriv φ₂ u * derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u))) =
          deriv φ₂ u * ∑ α : Fin 4, pderivE4 α τ (γ₂ (φ₂ u)) *
            derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]
      exact mul_nonneg hd_nn (hγ₂_fut (φ₂ u) (hφ₂_mem u))
  · rcases hbranch u hu with ⟨hΓ_eq, _, hderiv_eq⟩ | ⟨hΓ_eq, _, hderiv_eq⟩
    · simp_rw [hΓ_eq, hderiv_eq]
      have h1 :
          dotProduct (fun α => deriv φ₁ u * derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u))
            ((g4 (γ₁ (φ₁ u))).mulVec
              (fun α => deriv φ₁ u * derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u))) =
          (deriv φ₁ u) ^ 2 *
            dotProduct (fun α => derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u))
              ((g4 (γ₁ (φ₁ u))).mulVec (fun α => derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u))) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      have h2 :
          ε ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ₁ (φ₁ u)) *
            (deriv φ₁ u * derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u))) ^ 2 =
          (deriv φ₁ u) ^ 2 *
            (ε ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ₁ (φ₁ u)) *
              derivWithin (fun r => γ₁ r α) (Icc 0 1) (φ₁ u)) ^ 2) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hγ₁_wide (φ₁ u) (hφ₁_mem u)) (sq_nonneg _)
    · simp_rw [hΓ_eq, hderiv_eq]
      have h1 :
          dotProduct (fun α => deriv φ₂ u * derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u))
            ((g4 (γ₂ (φ₂ u))).mulVec
              (fun α => deriv φ₂ u * derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u))) =
          (deriv φ₂ u) ^ 2 *
            dotProduct (fun α => derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u))
              ((g4 (γ₂ (φ₂ u))).mulVec (fun α => derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u))) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      have h2 :
          ε ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ₂ (φ₂ u)) *
            (deriv φ₂ u * derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u))) ^ 2 =
          (deriv φ₂ u) ^ 2 *
            (ε ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ₂ (φ₂ u)) *
              derivWithin (fun r => γ₂ r α) (Icc 0 1) (φ₂ u)) ^ 2) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hγ₂_wide (φ₂ u) (hφ₂_mem u)) (sq_nonneg _)

/-- Uniform observer-metric norm bound on any compact `K ⊆ U`: there exists `M_lip ≥ 1` such that
every `1`-wide causal vector `v` (`vᵀ g4(p) v ≤ (dτ_p(v))²`, `0 ≤ dτ_p(v)`) at `p ∈ K` satisfies
`‖v‖ ≤ M_lip * dτ_p(v)`. -/
private lemma exists_observer_wide_norm_bound_compact4
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {K : Set SpacetimePt4} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M_lip : ℝ, 1 ≤ M_lip ∧ ∀ p ∈ K, ∀ v : SpacetimePt4,
      0 ≤ ∑ α : Fin 4, pderivE4 α τ p * v α →
      dotProduct (fun α => v α) ((g4 p).mulVec (fun α => v α)) ≤
        (∑ α : Fin 4, pderivE4 α τ p * v α) ^ 2 →
      ‖v‖ ≤ M_lip * (∑ α : Fin 4, pderivE4 α τ p * v α) := by
  by_cases hK_ne : K.Nonempty
  · have hginv3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => (g4 p)⁻¹ α β) U :=
      contDiffOn_inv_matrix4 hg4 fun p hp => ne_of_lt (hlor.det_neg p hp)
    have hdτ2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (pderivE4 α τ) U :=
      fun α => contDiffOn_pderivE4 hU (n := 2) hτ_cd α
    have hS_cont : ContinuousOn
        (fun p => - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p) K :=
      ((ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        (((hginv3 α β).of_le (by decide)).mul (hdτ2 α)).mul (hdτ2 β)).neg.continuousOn).mono hKU
    obtain ⟨p_κ, hp_κK, hp_κ_min⟩ := hK.exists_isMinOn hK_ne hS_cont
    let S_min : ℝ := - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p_κ)⁻¹ α β * pderivE4 α τ p_κ * pderivE4 β τ p_κ
    have hS_min_pos : 0 < S_min := neg_pos.mpr (htimelike p_κ (hKU hp_κK))
    have hκ_sq_ge : ∀ p ∈ K, S_min ≤ (timeGradNorm4 g4 τ p) ^ 2 := by
      intro p hp
      have hSp_pos : 0 < - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p :=
        neg_pos.mpr (htimelike p (hKU hp))
      dsimp [timeGradNorm4]
      rw [Real.sq_sqrt (le_of_lt hSp_pos)]
      exact hp_κ_min hp
    let Sph : Set SpacetimePt4 := Metric.sphere (0 : SpacetimePt4) 1
    have hSph_cpt : IsCompact Sph := isCompact_sphere (0 : SpacetimePt4) 1
    have hSph_ne : Sph.Nonempty := ⟨basisE4 0, by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [basisE4, EuclideanSpace.single]⟩
    let Q_H : SpacetimePt4 × SpacetimePt4 → ℝ := fun pw =>
      ∑ α : Fin 4, ∑ β : Fin 4, observerHCov4 g4 τ pw.1 α β * pw.2 α * pw.2 β
    have hH_cont : ∀ α β : Fin 4, ContinuousOn (fun p => observerHCov4 g4 τ p α β) K := by
      intro α β
      have hκ2_eq : ∀ p ∈ K, (timeGradNorm4 g4 τ p) ^ 2 =
          - ∑ μ : Fin 4, ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 μ τ p * pderivE4 ν τ p := by
        intro p hp
        dsimp [timeGradNorm4]
        exact Real.sq_sqrt (le_of_lt (neg_pos.mpr (htimelike p (hKU hp))))
      refine ContinuousOn.add ((hg4 α β).continuousOn.mono hKU) ?_
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ((hdτ2 α).continuousOn.mono hKU))
        ((hdτ2 β).continuousOn.mono hKU)
      refine ((continuousOn_const (c := (2 : ℝ))).div hS_cont fun p hp =>
        ne_of_gt (neg_pos.mpr (htimelike p (hKU hp)))).congr fun p hp => ?_
      dsimp; rw [hκ2_eq p hp]
    have hQ_cont : ContinuousOn Q_H (K ×ˢ Sph) := by
      refine continuousOn_finsetSum Finset.univ fun α _ =>
        continuousOn_finsetSum Finset.univ fun β _ => ?_
      have hw_α : Continuous fun pw : SpacetimePt4 × SpacetimePt4 => pw.2 α :=
        (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.comp continuous_snd
      have hw_β : Continuous fun pw : SpacetimePt4 × SpacetimePt4 => pw.2 β :=
        (EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).continuous.comp continuous_snd
      exact (((hH_cont α β).comp continuous_fst.continuousOn fun pw hpw => hpw.1).mul
        hw_α.continuousOn).mul hw_β.continuousOn
    obtain ⟨pw₀, hpw₀_mem, hpw₀_min⟩ := (hK.prod hSph_cpt).exists_isMinOn (hK_ne.prod hSph_ne) hQ_cont
    let c_H : ℝ := Q_H pw₀
    have hc_H_pos : 0 < c_H := by
      have hpd := (observerH_posDef hlor htimelike (hKU hpw₀_mem.1)).1
      have hw_ne : (fun α : Fin 4 => pw₀.2 α) ≠ 0 := by
        intro h0
        have hn1 : ‖pw₀.2‖ = 1 := by simpa [Sph] using hpw₀_mem.2
        have hw0 : pw₀.2 = 0 := by ext i; exact congrFun h0 i
        have hn0 : ‖pw₀.2‖ = 0 := norm_eq_zero.mpr hw0
        linarith
      have hpos := hpd.dotProduct_mulVec_pos hw_ne
      have heq : dotProduct (star fun α => pw₀.2 α)
          ((observerHCov4 g4 τ pw₀.1).mulVec (fun α => pw₀.2 α)) = c_H := by
        dsimp [c_H, Q_H]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rwa [heq] at hpos
    let M_lip : ℝ := max 1 (Real.sqrt ((1 + 2 / S_min) / c_H))
    refine ⟨M_lip, le_max_left _ _, fun p hp v hdτ_nn hwide => ?_⟩
    by_cases hv0 : v = 0
    · subst hv0
      rw [norm_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hdτ_nn
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
      let w : SpacetimePt4 := (1 / ‖v‖) • v
      have hw_sph : w ∈ Sph := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖v‖), one_div_mul_cancel hv_ne]
      have hQ_le : c_H ≤ Q_H (p, w) := hpw₀_min ⟨hp, hw_sph⟩
      have hQ_scale : Q_H (p, v) = ‖v‖ ^ 2 * Q_H (p, w) := by
        dsimp [Q_H, w]
        simp only [Fin.sum_univ_four]
        field_simp [hv_ne]
      have hH_lb : c_H * ‖v‖ ^ 2 ≤ Q_H (p, v) := by
        rw [hQ_scale, mul_comm (‖v‖ ^ 2)]; exact mul_le_mul_of_nonneg_right hQ_le (sq_nonneg _)
      have hQ_split : Q_H (p, v) =
          dotProduct (fun α => v α) ((g4 p).mulVec (fun α => v α)) +
          (2 / (timeGradNorm4 g4 τ p) ^ 2) * (∑ α : Fin 4, pderivE4 α τ p * v α) ^ 2 := by
        dsimp [Q_H, observerHCov4, dotProduct, Matrix.mulVec]
        simp only [Fin.sum_univ_four]; ring
      have h2_le : 2 / (timeGradNorm4 g4 τ p) ^ 2 ≤ 2 / S_min :=
        div_le_div_of_nonneg_left zero_le_two hS_min_pos (hκ_sq_ge p hp)
      have hQ_ub : Q_H (p, v) ≤ (1 + 2 / S_min) * (∑ α : Fin 4, pderivE4 α τ p * v α) ^ 2 := by
        rw [hQ_split]
        have h1 : (2 / (timeGradNorm4 g4 τ p) ^ 2) * (∑ α : Fin 4, pderivE4 α τ p * v α) ^ 2 ≤
            (2 / S_min) * (∑ α : Fin 4, pderivE4 α τ p * v α) ^ 2 :=
          mul_le_mul_of_nonneg_right h2_le (sq_nonneg _)
        linarith
      have hsq_le : ‖v‖ ^ 2 ≤ ((1 + 2 / S_min) / c_H) * (∑ α : Fin 4, pderivE4 α τ p * v α) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_H_pos, mul_comm]
        exact le_trans hH_lb hQ_ub
      have hsqrt_le := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (norm_nonneg v), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hdτ_nn] at hsqrt_le
      exact le_trans hsqrt_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hdτ_nn)
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    exact ⟨1, le_rfl, fun _ hp => False.elim hp⟩

private lemma exists_carleman_perturbed_tail_in_fat2
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    {V_norm : SpacetimePt4 → SpacetimePt4}
    (hV_cd1 : ContDiffOn ℝ 1 V_norm U)
    (hV_dτ : ∀ p ∈ U, ∑ α : Fin 4, pderivE4 α τ p * V_norm p α = 1)
    (hV_g : ∀ p ∈ U, ∀ α : Fin 4,
      ∑ β : Fin 4, g4 p α β * V_norm p β = - pderivE4 α τ p / (timeGradNorm4 g4 τ p) ^ 2)
    (hV_norm : ∀ p ∈ U,
      dotProduct (fun α => V_norm p α) ((g4 p).mulVec (fun α => V_norm p α)) =
        - 1 / (timeGradNorm4 g4 τ p) ^ 2)
    {K_star K_fat K_fat2 : Set SpacetimePt4}
    (hK_fat_sub2 : K_fat ⊆ K_fat2)
    (hK_fat2_U : K_fat2 ⊆ U)
    {r_margin : ℝ} (hr_margin_pos : 0 < r_margin)
    (hinfDist_iff_fat : ∀ z : SpacetimePt4, z ∈ K_fat ↔ Metric.infDist z K_star ≤ r_margin)
    (hinfDist_mem_fat2 : ∀ z : SpacetimePt4,
      Metric.infDist z K_star ≤ 2 * r_margin → z ∈ K_fat2)
    {M_lip c_1 M_V C_g L_dτ M_dτ T_max Λ_0 C_τ δ ε₀ : ℝ}
    (hM_lip_ge1 : 1 ≤ M_lip)
    (hM_lip_bd : ∀ p ∈ K_fat, ∀ v : SpacetimePt4,
      0 ≤ ∑ α : Fin 4, pderivE4 α τ p * v α →
      dotProduct (fun α => v α) ((g4 p).mulVec (fun α => v α)) ≤
        (∑ α : Fin 4, pderivE4 α τ p * v α) ^ 2 →
      ‖v‖ ≤ M_lip * (∑ α : Fin 4, pderivE4 α τ p * v α))
    (hc_1_pos : 0 < c_1)
    (hc_1_le : ∀ q ∈ K_fat2, c_1 ≤ 1 / (timeGradNorm4 g4 τ q) ^ 2)
    (hM_V_ge1 : 1 ≤ M_V) (hM_V_pos : 0 < M_V)
    (hV_le : ∀ q ∈ K_fat2, ‖V_norm q‖ ≤ M_V)
    (hC_g_nn : 0 ≤ C_g)
    (hg_quad_diff : ∀ q₁ ∈ K_fat2, ∀ q₂ ∈ K_fat2, ∀ ξ : SpacetimePt4,
      |dotProduct (fun α => ξ α) ((g4 q₂).mulVec (fun α => ξ α)) -
       dotProduct (fun α => ξ α) ((g4 q₁).mulVec (fun α => ξ α))| ≤
      C_g * ‖q₂ - q₁‖ * ‖ξ‖ ^ 2)
    (hL_dτ_nn : 0 ≤ L_dτ)
    (hdτ_vec_diff : ∀ q₁ ∈ K_fat2, ∀ q₂ ∈ K_fat2, ∀ ξ : SpacetimePt4,
      |∑ α : Fin 4, (pderivE4 α τ q₂ - pderivE4 α τ q₁) * ξ α| ≤
      L_dτ * ‖q₂ - q₁‖ * ‖ξ‖)
    (hdτ_sum_le : ∀ q ∈ K_fat2, ∑ α : Fin 4, |pderivE4 α τ q| ≤ M_dτ)
    {p_star : SpacetimePt4} (hT_max_pos : 0 < T_max) (hT_max_eq : T_max = τ p_star + 1)
    (hΛ_0_ge1 : 1 ≤ Λ_0) (hΛ_0_pos : 0 < Λ_0)
    (hΛ_0_lb_dτ : 4 * (L_dτ + 1) * M_V * (M_lip + M_V) ≤ Λ_0)
    (hΛ_0_lb_g : (2 * C_g * M_V * M_lip ^ 2 + 2 * C_g * M_V ^ 3) / c_1 ≤ Λ_0)
    (hC_τ_pos : 0 < C_τ) (hC_τ_ge : L_dτ * M_V * M_lip + M_dτ * M_V ≤ C_τ)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hδ_margin : δ * (M_V + M_lip * C_τ * T_max + 1) ≤ r_margin / 4)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1)
    (hε₀_sq_le : ε₀ ^ 2 ≤ c_1 * δ * Real.exp (- Λ_0 * T_max))
    {γ : ℝ → SpacetimePt4} {a : ℝ}
    (ha_Icc : a ∈ Icc (0 : ℝ) 1) (ha_lt1 : a < 1)
    (hγ_cd : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1))
    (hγ_U : MapsTo γ (Icc (0 : ℝ) 1) U)
    (hτ0_nn : 0 ≤ τ (γ 0))
    (hγ1 : γ 1 = p_star)
    (hγ_fut : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s)
    (hγ_wide : ∀ s ∈ Icc (0 : ℝ) 1,
      dotProduct (fun α => derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s)
        ((g4 (γ s)).mulVec (fun α => derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s)) ≤
      ε₀ ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s) ^ 2)
    (hγ_in_fat : ∀ s ∈ Icc a 1, γ s ∈ K_fat) :
    let σ_fn : ℝ → ℝ := fun s =>
      ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s
    0 < 1 - a ∧
    0 ≤ τ (γ a) ∧
    ContinuousOn σ_fn (Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (derivWithin γ (Icc (0 : ℝ) 1) s) (Icc (0 : ℝ) 1) s ∧
      (∀ α : Fin 4, derivWithin γ (Icc (0 : ℝ) 1) s α =
        derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => τ (γ r)) (σ_fn s) (Icc (0 : ℝ) 1) s) ∧
    (∀ s ∈ Icc a 1, ‖derivWithin γ (Icc (0 : ℝ) 1) s‖ ≤ M_lip * σ_fn s) ∧
    ∃ η : ℝ → SpacetimePt4,
      η 1 = p_star ∧
      ContDiffOn ℝ 1 η (Icc a 1) ∧
      (∀ s ∈ Icc a 1, η s ∈ K_fat2) ∧
      (∀ s ∈ Icc a 1, ‖η s - γ s‖ ≤ δ * M_V) ∧
      (∀ s ∈ Icc a 1, |τ (η s) - τ (γ s)| ≤ C_τ * T_max * δ) ∧
      (∀ s ∈ Icc a 1,
        0 ≤ ∑ α : Fin 4, pderivE4 α τ (η s) * derivWithin (fun r => η r α) (Icc a 1) s) ∧
      (∀ s ∈ Icc a 1,
        dotProduct (fun α => derivWithin (fun r => η r α) (Icc a 1) s)
          ((g4 (η s)).mulVec (fun α => derivWithin (fun r => η r α) (Icc a 1) s)) ≤ 0) := by
  intro σ_fn_out
  have hdτ2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (pderivE4 α τ) U :=
    fun α => contDiffOn_pderivE4 hU (n := 2) hτ_cd α
  have hud01 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hud_a1 : UniqueDiffOn ℝ (Icc a 1) := uniqueDiffOn_Icc ha_lt1
  have hγ_deriv_vec : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (derivWithin γ (Icc 0 1) s) (Icc 0 1) s ∧
      (∀ α : Fin 4, derivWithin γ (Icc 0 1) s α =
        derivWithin (fun r => γ r α) (Icc 0 1) s) := by
    intro s hs
    have hd : HasDerivWithinAt γ (derivWithin γ (Icc 0 1) s) (Icc 0 1) s :=
      (hγ_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    refine ⟨hd, fun α => ?_⟩
    have hc := (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd
    exact (hc.derivWithin (hud01 s hs)).symm
  have hτγ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => τ (γ r))
        (∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc 0 1) s)
        (Icc 0 1) s := by
    intro s hs
    have hdγ := (hγ_deriv_vec s hs).1
    have hcoord := (hγ_deriv_vec s hs).2
    have hτ_d : DifferentiableAt ℝ τ (γ s) :=
      differentiableAt_of_contDiffOn hU (by decide) hτ_cd (hγ_U hs)
    have hcomp : HasDerivWithinAt (τ ∘ γ) (fderiv ℝ τ (γ s) (derivWithin γ (Icc 0 1) s)) (Icc 0 1) s :=
      hτ_d.hasFDerivAt.comp_hasDerivWithinAt s hdγ
    have hdecomp : fderiv ℝ τ (γ s) (derivWithin γ (Icc 0 1) s) =
        ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc 0 1) s := by
      have hv : derivWithin γ (Icc 0 1) s =
          ∑ α : Fin 4, (derivWithin γ (Icc 0 1) s α) • basisE4 α := by
        ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, smul_eq_mul, hcoord α, mul_comm]; rfl
    rw [hdecomp] at hcomp
    exact hcomp
  have hτγ_mono : MonotoneOn (fun r => τ (γ r)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs => (hτγ_deriv s hs).continuousWithinAt)
      (fun s hs => ((hτγ_deriv s (interior_subset hs)).hasDerivAt
        (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1)
          (by rw [interior_Icc] at hs; exact hs.2))).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [interior_Icc] at hs
    have hd := (hτγ_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    rw [hd.deriv]
    exact hγ_fut s (Ioo_subset_Icc_self hs)
  have hτa_nn : 0 ≤ τ (γ a) :=
    le_trans hτ0_nn (hτγ_mono ⟨le_rfl, zero_le_one⟩ ha_Icc ha_Icc.1)
  have hτa_le_star : τ (γ a) ≤ τ p_star := by
    have h1 := hτγ_mono ha_Icc ⟨zero_le_one, le_rfl⟩ ha_Icc.2
    change τ (γ a) ≤ τ (γ 1) at h1
    rwa [hγ1] at h1
  -- Carleman-tilted integral perturbation on `Icc a 1`
  let σ_fn : ℝ → ℝ := fun s =>
    ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s
  let θ_fn : ℝ → ℝ := fun s => (τ (γ s) - τ (γ a)) + (s - a) / (1 - a)
  let Θ_fn : ℝ → ℝ := fun s => σ_fn s + 1 / (1 - a)
  let φ_fn : ℝ → ℝ := fun s => δ * Real.exp (- Λ_0 * θ_fn s)
  let ψ_fn : ℝ → ℝ := fun s => φ_fn s * Θ_fn s
  let F_int : ℝ → SpacetimePt4 := fun r => ψ_fn r • V_norm (γ r)
  have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
  have hθ_nonneg : ∀ s ∈ Icc a 1, 0 ≤ θ_fn s := fun s hs => by
    dsimp [θ_fn]
    have h1 : τ (γ a) ≤ τ (γ s) := hτγ_mono ha_Icc ⟨le_trans ha_Icc.1 hs.1, hs.2⟩ hs.1
    exact add_nonneg (by linarith) (div_nonneg (by linarith [hs.1]) (le_of_lt h1ma_pos))
  have hθ1_le : θ_fn 1 ≤ T_max := by
    dsimp [θ_fn]; rw [hT_max_eq]
    rw [hγ1, div_self (ne_of_gt h1ma_pos)]
    linarith
  have hθ_deriv_a1 : ∀ s ∈ Icc a 1, HasDerivWithinAt θ_fn (Θ_fn s) (Icc a 1) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_Icc.1 hs.1, hs.2⟩
    have h1 := ((hτγ_deriv s hs01).mono (Icc_subset_Icc_left ha_Icc.1)).fun_sub
      (hasDerivWithinAt_const s (Icc a 1) (τ (γ a)))
    have h2 : HasDerivWithinAt (fun r : ℝ => (r - a) / (1 - a)) (1 / (1 - a)) (Icc a 1) s := by
      have hsub := ((hasDerivWithinAt_id s (Icc a 1)).fun_sub
        (hasDerivWithinAt_const s (Icc a 1) a)).div_const (1 - a)
      exact hsub.congr_deriv (by ring)
    exact (h1.fun_add h2).congr_deriv (by dsimp [Θ_fn, σ_fn]; ring)
  have hΘ_pos : ∀ s ∈ Icc a 1, 0 < Θ_fn s := fun s hs => by
    dsimp [Θ_fn, σ_fn]
    exact add_pos_of_nonneg_of_pos (hγ_fut s ⟨le_trans ha_Icc.1 hs.1, hs.2⟩)
      (div_pos zero_lt_one h1ma_pos)
  have hθ_le_Tmax : ∀ s ∈ Icc a 1, θ_fn s ≤ T_max := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_Icc.1 hs.1, hs.2⟩
    have h1 : τ (γ s) ≤ τ p_star := by
      have hm := hτγ_mono hs01 ⟨zero_le_one, le_rfl⟩ hs.2
      change τ (γ s) ≤ τ (γ 1) at hm
      rwa [hγ1] at hm
    have h2 : (s - a) / (1 - a) ≤ 1 := (div_le_one h1ma_pos).mpr (by linarith [hs.2])
    dsimp [θ_fn]; rw [hT_max_eq]
    linarith
  have hσ_cont : ContinuousOn σ_fn (Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum Finset.univ fun α _ => ?_
    have hp : ContinuousOn (fun s => pderivE4 α τ (γ s)) (Icc (0 : ℝ) 1) :=
      ((hdτ2 α).continuousOn.comp hγ_cd.continuousOn hγ_U)
    have hγc : ContDiffOn ℝ ((0 : ℕ) + 1) (fun r => γ r α) (Icc (0 : ℝ) 1) :=
      ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hγ_cd
    have hd : ContinuousOn (derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      ((contDiffOn_succ_iff_derivWithin hud01).mp hγc).2.2.continuousOn
    exact hp.mul hd
  have hF_cont : ContinuousOn F_int (Icc a 1) := by
    have hsub : Icc a 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ha_Icc.1
    have hθ_cont : ContinuousOn θ_fn (Icc a 1) := fun s hs => (hθ_deriv_a1 s hs).continuousWithinAt
    have hφ_cont : ContinuousOn φ_fn (Icc a 1) :=
      continuousOn_const.mul ((continuousOn_const.mul hθ_cont).rexp)
    have hΘ_cont : ContinuousOn Θ_fn (Icc a 1) := (hσ_cont.mono hsub).add continuousOn_const
    have hVγ_cont : ContinuousOn (fun r => V_norm (γ r)) (Icc a 1) :=
      hV_cd1.continuousOn.comp (hγ_cd.continuousOn.mono hsub) (fun s hs => hγ_U (hsub hs))
    exact (hφ_cont.mul hΘ_cont).smul hVγ_cont
  let η : ℝ → SpacetimePt4 := fun s =>
    γ s - ((∫ r in a..1, F_int r) - (∫ r in a..s, F_int r))
  have hη1 : η 1 = p_star := by
    dsimp [η]; rw [sub_self, sub_zero, hγ1]
  have hη_diff_int : ∀ s ∈ Icc a 1, η s - γ s = - ∫ r in s..1, F_int r := by
    intro s hs
    have hint1 : IntervalIntegrable F_int volume a s :=
      (hF_cont.mono (uIcc_subset_Icc ⟨le_rfl, le_of_lt ha_lt1⟩ hs)).intervalIntegrable
    have hint2 : IntervalIntegrable F_int volume s 1 :=
      (hF_cont.mono (uIcc_subset_Icc hs ⟨le_of_lt ha_lt1, le_rfl⟩)).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    dsimp [η]
    rw [← hadj]
    abel
  have hη_dist_φ : ∀ s ∈ Icc a 1, ‖η s - γ s‖ ≤ (M_V / Λ_0) * φ_fn s := by
    intro s hs
    rw [hη_diff_int s hs, norm_neg]
    let g_dom : ℝ → ℝ := fun r => M_V * ψ_fn r
    have hg_cont : ContinuousOn g_dom (Icc a 1) := by
      have hsub : Icc a 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ha_Icc.1
      have hθ_cont : ContinuousOn θ_fn (Icc a 1) := fun z hz => (hθ_deriv_a1 z hz).continuousWithinAt
      exact continuousOn_const.mul ((continuousOn_const.mul ((continuousOn_const.mul hθ_cont).rexp)).mul
        ((hσ_cont.mono hsub).add continuousOn_const))
    have hnorm_le : ∀ r ∈ Icc s 1, ‖F_int r‖ ≤ g_dom r := by
      intro r hr
      have hr_a1 : r ∈ Icc a 1 := ⟨le_trans hs.1 hr.1, hr.2⟩
      have hψ_pos : 0 < ψ_fn r := mul_pos (by dsimp [φ_fn]; positivity) (hΘ_pos r hr_a1)
      dsimp [F_int, g_dom]
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hψ_pos), mul_comm]
      exact mul_le_mul_of_nonneg_right (hV_le (γ r) (hK_fat_sub2 (hγ_in_fat r hr_a1))) (le_of_lt hψ_pos)
    have hint_le : ‖∫ r in s..1, F_int r‖ ≤ ∫ r in s..1, g_dom r :=
      intervalIntegral.norm_integral_le_of_norm_le hs.2
        (Eventually.of_forall fun r hr => hnorm_le r (Ioc_subset_Icc_self hr))
        (hg_cont.mono (uIcc_subset_Icc hs ⟨le_of_lt ha_lt1, le_rfl⟩)).intervalIntegrable
    let P_antideriv : ℝ → ℝ := fun r => - (M_V / Λ_0) * φ_fn r
    have hP_cont : ContinuousOn P_antideriv (uIcc s 1) := by
      rw [uIcc_of_le hs.2]
      have hθ_cont : ContinuousOn θ_fn (Icc s 1) :=
        fun z hz => (hθ_deriv_a1 z ⟨le_trans hs.1 hz.1, hz.2⟩).continuousWithinAt.mono
          (Icc_subset_Icc_left hs.1)
      exact continuousOn_const.mul (continuousOn_const.mul ((continuousOn_const.mul hθ_cont).rexp))
    have hP_deriv : ∀ r ∈ Ioo (min s 1) (max s 1),
        HasDerivWithinAt P_antideriv (g_dom r) (Ioi r) r := by
      intro r hr
      rw [min_eq_left hs.2, max_eq_right hs.2] at hr
      have hr_a1 : r ∈ Icc a 1 := ⟨le_trans hs.1 (le_of_lt hr.1), le_of_lt hr.2⟩
      have hθ_at : HasDerivAt θ_fn (Θ_fn r) r :=
        (hθ_deriv_a1 r hr_a1).hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt hs.1 hr.1) hr.2)
      have hexp_d : HasDerivAt (fun z => Real.exp (- Λ_0 * θ_fn z))
          (Real.exp (- Λ_0 * θ_fn r) * (- Λ_0 * Θ_fn r)) r :=
        ((hθ_at.const_mul (- Λ_0)).congr_deriv (by ring)).exp
      have hP_at : HasDerivAt P_antideriv (g_dom r) r := by
        have h1 := (hexp_d.const_mul δ).const_mul (- (M_V / Λ_0))
        refine h1.congr_deriv ?_
        dsimp [g_dom, ψ_fn, φ_fn]
        field_simp [ne_of_gt hΛ_0_pos]
      exact hP_at.hasDerivWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hP_cont hP_deriv
      (hg_cont.mono (uIcc_subset_Icc hs ⟨le_of_lt ha_lt1, le_rfl⟩)).intervalIntegrable
    rw [hftc] at hint_le
    have hP1_nn : 0 ≤ - P_antideriv 1 := by
      dsimp [P_antideriv, φ_fn]; simp only [neg_mul, neg_neg]; positivity
    calc ‖∫ r in s..1, F_int r‖ ≤ P_antideriv 1 - P_antideriv s := hint_le
      _ ≤ - P_antideriv s := by linarith
      _ = (M_V / Λ_0) * φ_fn s := by dsimp [P_antideriv]; ring
  have hφ_le_δ : ∀ s ∈ Icc a 1, φ_fn s ≤ δ := fun s hs => by
    dsimp [φ_fn]
    have h1 : Real.exp (- Λ_0 * θ_fn s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hθ_nonneg s hs))
    calc δ * Real.exp (- Λ_0 * θ_fn s) ≤ δ * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
      _ = δ := mul_one δ
  have hη_dist_δ : ∀ s ∈ Icc a 1, ‖η s - γ s‖ ≤ δ * M_V := fun s hs => by
    calc ‖η s - γ s‖ ≤ (M_V / Λ_0) * φ_fn s := hη_dist_φ s hs
      _ ≤ M_V * δ := by
          have h1 : M_V / Λ_0 ≤ M_V := div_le_self (le_of_lt hM_V_pos) hΛ_0_ge1
          exact mul_le_mul h1 (hφ_le_δ s hs) (by dsimp [φ_fn]; positivity) (le_of_lt hM_V_pos)
      _ = δ * M_V := mul_comm _ _
  have hη_in_fat2 : ∀ s ∈ Icc a 1, η s ∈ K_fat2 := by
    intro s hs
    apply hinfDist_mem_fat2
    calc Metric.infDist (η s) K_star
        ≤ Metric.infDist (γ s) K_star + dist (η s) (γ s) := Metric.infDist_le_infDist_add_dist
      _ ≤ r_margin + δ * M_V := add_le_add ((hinfDist_iff_fat (γ s)).mp (hγ_in_fat s hs))
          (by simpa [dist_eq_norm] using hη_dist_δ s hs)
      _ ≤ 2 * r_margin := by
          have : δ * M_V ≤ r_margin / 4 := by
            have h1 : 0 ≤ δ * (M_lip * C_τ * T_max + 1) := by positivity
            linarith
          linarith
  have hI_deriv : ∀ s ∈ Icc a 1,
      HasDerivWithinAt (fun u => ∫ r in a..u, F_int r) (F_int s) (Icc a 1) s := by
    intro s hs
    have : Fact (s ∈ Icc a 1) := ⟨hs⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (hF_cont.mono (uIcc_subset_Icc ⟨le_rfl, le_of_lt ha_lt1⟩ hs)).intervalIntegrable
      (hF_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
      (hF_cont s hs)
  have hη_deriv_a1 : ∀ s ∈ Icc a 1,
      HasDerivWithinAt η (derivWithin γ (Icc 0 1) s + F_int s) (Icc a 1) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_Icc.1 hs.1, hs.2⟩
    have hdγ := ((hγ_deriv_vec s hs01).1).mono (Icc_subset_Icc_left ha_Icc.1)
    have hdI := ((hasDerivWithinAt_const s (Icc a 1) (∫ r in a..1, F_int r)).fun_sub
      (hI_deriv s hs))
    exact (hdγ.fun_sub hdI).congr_deriv (by abel)
  have hη_cd1 : ContDiffOn ℝ 1 η (Icc a 1) := by
    have hI_cd1 : ContDiffOn ℝ 1 (fun u => ∫ r in a..u, F_int r) (Icc a 1) := by
      have h1 : ContDiffOn ℝ ((0 : ℕ) + 1) (fun u => ∫ r in a..u, F_int r) (Icc a 1) := by
        rw [contDiffOn_succ_iff_derivWithin hud_a1]
        refine ⟨fun s hs => (hI_deriv s hs).differentiableWithinAt, by simp, ?_⟩
        exact contDiffOn_zero.mpr hF_cont |>.congr fun s hs => (hI_deriv s hs).derivWithin (hud_a1 s hs)
      simpa using h1
    exact ((hγ_cd.mono (Icc_subset_Icc_left ha_Icc.1)).sub
      (contDiffOn_const.sub hI_cd1))
  have hη_coord_d : ∀ s ∈ Icc a 1, ∀ α : Fin 4,
      derivWithin (fun r => η r α) (Icc a 1) s =
        derivWithin (fun r => γ r α) (Icc 0 1) s + ψ_fn s * V_norm (γ s) α := by
    intro s hs α
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_Icc.1 hs.1, hs.2⟩
    have hc := (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hη_deriv_a1 s hs)
    exact (hc.derivWithin (hud_a1 s hs)).trans
      (by simp [F_int, (hγ_deriv_vec s hs01).2 α, smul_eq_mul])
  have hγ'_norm_le : ∀ s ∈ Icc a 1, ‖derivWithin γ (Icc 0 1) s‖ ≤ M_lip * σ_fn s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_Icc.1 hs.1, hs.2⟩
    have hcoord := (hγ_deriv_vec s hs01).2
    refine le_trans (hM_lip_bd (γ s) (hγ_in_fat s hs) (derivWithin γ (Icc 0 1) s) ?_ ?_) ?_
    · simp_rw [hcoord]; exact hγ_fut s hs01
    · simp_rw [hcoord]
      refine le_trans (hγ_wide s hs01) ?_
      have h1 : ε₀ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (le_of_lt hε₀_pos) hε₀_le1 2
      simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg (σ_fn s))
    · simp_rw [hcoord]; exact le_rfl
  have hη_fut_a1 : ∀ s ∈ Icc a 1,
      0 ≤ ∑ α : Fin 4, pderivE4 α τ (η s) * derivWithin (fun r => η r α) (Icc a 1) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_Icc.1 hs.1, hs.2⟩
    simp_rw [hη_coord_d s hs]
    let ξ : SpacetimePt4 := derivWithin γ (Icc 0 1) s + F_int s
    have hξ_coord : ∀ α : Fin 4,
        derivWithin (fun r => γ r α) (Icc 0 1) s + ψ_fn s * V_norm (γ s) α = ξ α := by
      intro α; simp [ξ, F_int, (hγ_deriv_vec s hs01).2 α, smul_eq_mul]
    simp_rw [hξ_coord]
    have hsplit :
        (∑ α : Fin 4, pderivE4 α τ (η s) * ξ α) =
        (∑ α : Fin 4, pderivE4 α τ (γ s) * ξ α) +
        (∑ α : Fin 4, (pderivE4 α τ (η s) - pderivE4 α τ (γ s)) * ξ α) := by
      simp only [Fin.sum_univ_four]; ring
    have hbase : (∑ α : Fin 4, pderivE4 α τ (γ s) * ξ α) = σ_fn s + ψ_fn s := by
      simp_rw [← hξ_coord]
      have h1 :
          (∑ α : Fin 4, pderivE4 α τ (γ s) *
            (derivWithin (fun r => γ r α) (Icc 0 1) s + ψ_fn s * V_norm (γ s) α)) =
          σ_fn s + ψ_fn s * (∑ α : Fin 4, pderivE4 α τ (γ s) * V_norm (γ s) α) := by
        dsimp [σ_fn]; simp only [Fin.sum_univ_four]; ring
      rw [h1, hV_dτ (γ s) (hγ_U hs01), mul_one]
    have hψ_pos : 0 < ψ_fn s := mul_pos (by dsimp [φ_fn]; positivity) (hΘ_pos s hs)
    have hξ_norm : ‖ξ‖ ≤ M_lip * σ_fn s + M_V * ψ_fn s := by
      calc ‖ξ‖ ≤ ‖derivWithin γ (Icc 0 1) s‖ + ‖F_int s‖ := norm_add_le _ _
        _ ≤ M_lip * σ_fn s + ψ_fn s * M_V := by
            refine add_le_add (hγ'_norm_le s hs) ?_
            dsimp [F_int]
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hψ_pos)]
            exact mul_le_mul_of_nonneg_left (hV_le (γ s) (hK_fat_sub2 (hγ_in_fat s hs)))
              (le_of_lt hψ_pos)
        _ = M_lip * σ_fn s + M_V * ψ_fn s := by ring
    have herr := hdτ_vec_diff (γ s) (hK_fat_sub2 (hγ_in_fat s hs)) (η s) (hη_in_fat2 s hs) ξ
    have hφ_le1 : φ_fn s ≤ 1 := le_trans (hφ_le_δ s hs) hδ_le1
    have herr_bd :
        |∑ α : Fin 4, (pderivE4 α τ (η s) - pderivE4 α τ (γ s)) * ξ α| ≤
        (1 / 2) * (σ_fn s + ψ_fn s) := by
      calc |∑ α : Fin 4, (pderivE4 α τ (η s) - pderivE4 α τ (γ s)) * ξ α|
          ≤ L_dτ * ((M_V / Λ_0) * φ_fn s) * (M_lip * σ_fn s + M_V * ψ_fn s) :=
            le_trans herr (mul_le_mul (mul_le_mul_of_nonneg_left (hη_dist_φ s hs) hL_dτ_nn)
              hξ_norm (norm_nonneg _) (mul_nonneg hL_dτ_nn (by dsimp [φ_fn]; positivity)))
        _ ≤ L_dτ * (M_V / Λ_0) * 1 * ((M_lip + M_V) * (σ_fn s + ψ_fn s)) := by
            have hσ_nn : 0 ≤ σ_fn s := hγ_fut s hs01
            have h1 : M_lip * σ_fn s + M_V * ψ_fn s ≤ (M_lip + M_V) * (σ_fn s + ψ_fn s) := by
              have h_id : (M_lip + M_V) * (σ_fn s + ψ_fn s) - (M_lip * σ_fn s + M_V * ψ_fn s) =
                  M_V * σ_fn s + M_lip * ψ_fn s := by ring
              have h_nn : 0 ≤ M_V * σ_fn s + M_lip * ψ_fn s :=
                add_nonneg (mul_nonneg (le_of_lt hM_V_pos) hσ_nn)
                  (mul_nonneg (le_trans zero_le_one hM_lip_ge1) (le_of_lt hψ_pos))
              linarith only [h_id, h_nn]
            calc L_dτ * ((M_V / Λ_0) * φ_fn s) * (M_lip * σ_fn s + M_V * ψ_fn s)
                = (L_dτ * (M_V / Λ_0)) * φ_fn s * (M_lip * σ_fn s + M_V * ψ_fn s) := by ring
              _ ≤ (L_dτ * (M_V / Λ_0)) * 1 * ((M_lip + M_V) * (σ_fn s + ψ_fn s)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hφ_le1 (by positivity)) h1
                    (by positivity) (by positivity)
        _ ≤ (1 / 2) * (σ_fn s + ψ_fn s) := by
            have hσ_nn : 0 ≤ σ_fn s := hγ_fut s hs01
            have hcoef : L_dτ * (M_V / Λ_0) * 1 * (M_lip + M_V) ≤ 1 / 2 := by
              rw [mul_one, show L_dτ * (M_V / Λ_0) * (M_lip + M_V) =
                (L_dτ * M_V * (M_lip + M_V)) / Λ_0 by ring, div_le_iff₀ hΛ_0_pos]
              have h_id : 4 * (L_dτ + 1) * M_V * (M_lip + M_V) - 2 * (L_dτ * M_V * (M_lip + M_V)) =
                  (2 * L_dτ + 4) * (M_V * (M_lip + M_V)) := by ring
              have h_nn : 0 ≤ (2 * L_dτ + 4) * (M_V * (M_lip + M_V)) :=
                mul_nonneg (by linarith only [hL_dτ_nn])
                  (mul_nonneg (le_of_lt hM_V_pos) (by linarith only [hM_lip_ge1, hM_V_ge1]))
              linarith only [hΛ_0_lb_dτ, h_id, h_nn]
            calc L_dτ * (M_V / Λ_0) * 1 * ((M_lip + M_V) * (σ_fn s + ψ_fn s))
                = (L_dτ * (M_V / Λ_0) * 1 * (M_lip + M_V)) * (σ_fn s + ψ_fn s) := by ring
              _ ≤ (1 / 2) * (σ_fn s + ψ_fn s) :=
                  mul_le_mul_of_nonneg_right hcoef (by linarith only [hσ_nn, hψ_pos])
    rw [hsplit, hbase]
    have hlow := (abs_le.mp herr_bd).1
    have hσ_nn : 0 ≤ σ_fn s := hγ_fut s hs01
    linarith only [hlow, hσ_nn, hψ_pos]
  have hη_causal_a1 : ∀ s ∈ Icc a 1,
      dotProduct (fun α => derivWithin (fun r => η r α) (Icc a 1) s)
        ((g4 (η s)).mulVec (fun α => derivWithin (fun r => η r α) (Icc a 1) s)) ≤ 0 := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_Icc.1 hs.1, hs.2⟩
    simp_rw [hη_coord_d s hs]
    let w : SpacetimePt4 := derivWithin γ (Icc 0 1) s
    let ξ : SpacetimePt4 := w + F_int s
    have hξ_coord : ∀ α : Fin 4,
        derivWithin (fun r => γ r α) (Icc 0 1) s + ψ_fn s * V_norm (γ s) α = ξ α := by
      intro α; simp [ξ, w, F_int, (hγ_deriv_vec s hs01).2 α, smul_eq_mul]
    simp_rw [hξ_coord]
    have hgsym : ∀ α β : Fin 4, g4 (γ s) α β = g4 (γ s) β α :=
      fun α β => congrFun (congrFun (hlor.symm (γ s) (hγ_U hs01)).eq β) α
    have hκ2_ge : c_1 ≤ 1 / (timeGradNorm4 g4 τ (γ s)) ^ 2 :=
      hc_1_le (γ s) (hK_fat_sub2 (hγ_in_fat s hs))
    have hσ_nn : 0 ≤ σ_fn s := hγ_fut s hs01
    have hφ_pos : 0 < φ_fn s := by dsimp [φ_fn]; positivity
    have hψ_pos : 0 < ψ_fn s := mul_pos hφ_pos (hΘ_pos s hs)
    have hexpand_γ :
        dotProduct (fun α => ξ α) ((g4 (γ s)).mulVec (fun α => ξ α)) =
        dotProduct (fun α => derivWithin (fun r => γ r α) (Icc 0 1) s)
          ((g4 (γ s)).mulVec (fun α => derivWithin (fun r => γ r α) (Icc 0 1) s)) -
        2 * ψ_fn s * (1 / (timeGradNorm4 g4 τ (γ s)) ^ 2) * σ_fn s -
        (ψ_fn s) ^ 2 * (1 / (timeGradNorm4 g4 τ (γ s)) ^ 2) := by
      have hw_c : ∀ α : Fin 4, w α = derivWithin (fun r => γ r α) (Icc 0 1) s :=
        (hγ_deriv_vec s hs01).2
      have hξ_c : ∀ α : Fin 4, ξ α = derivWithin (fun r => γ r α) (Icc 0 1) s + ψ_fn s * V_norm (γ s) α :=
        fun α => (hξ_coord α).symm
      simp_rw [hξ_c]
      have hbilin :
          dotProduct (fun α => derivWithin (fun r => γ r α) (Icc 0 1) s + ψ_fn s * V_norm (γ s) α)
            ((g4 (γ s)).mulVec
              (fun α => derivWithin (fun r => γ r α) (Icc 0 1) s + ψ_fn s * V_norm (γ s) α)) =
          dotProduct (fun α => derivWithin (fun r => γ r α) (Icc 0 1) s)
            ((g4 (γ s)).mulVec (fun α => derivWithin (fun r => γ r α) (Icc 0 1) s)) +
          2 * ψ_fn s * (∑ α : Fin 4, derivWithin (fun r => γ r α) (Icc 0 1) s *
            (∑ β : Fin 4, g4 (γ s) α β * V_norm (γ s) β)) +
          (ψ_fn s) ^ 2 * dotProduct (fun α => V_norm (γ s) α)
            ((g4 (γ s)).mulVec (fun α => V_norm (γ s) α)) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
          hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
        ring
      rw [hbilin, hV_norm (γ s) (hγ_U hs01)]
      simp_rw [hV_g (γ s) (hγ_U hs01)]
      dsimp only [σ_fn]
      simp only [Fin.sum_univ_four]
      ring
    have hq_γ_le :
        dotProduct (fun α => ξ α) ((g4 (γ s)).mulVec (fun α => ξ α)) ≤
        ε₀ ^ 2 * (σ_fn s) ^ 2 - 2 * c_1 * ψ_fn s * σ_fn s - c_1 * (ψ_fn s) ^ 2 := by
      rw [hexpand_γ]
      have h1 := hγ_wide s hs01
      have h2 : 2 * c_1 * ψ_fn s * σ_fn s ≤
          2 * ψ_fn s * (1 / (timeGradNorm4 g4 τ (γ s)) ^ 2) * σ_fn s := by
        have : c_1 * (2 * ψ_fn s * σ_fn s) ≤
            (1 / (timeGradNorm4 g4 τ (γ s)) ^ 2) * (2 * ψ_fn s * σ_fn s) :=
          mul_le_mul_of_nonneg_right hκ2_ge (by positivity)
        linarith
      have h3 : c_1 * (ψ_fn s) ^ 2 ≤ (ψ_fn s) ^ 2 * (1 / (timeGradNorm4 g4 τ (γ s)) ^ 2) := by
        rw [mul_comm (ψ_fn s ^ 2)]
        exact mul_le_mul_of_nonneg_right hκ2_ge (sq_nonneg _)
      dsimp only [σ_fn] at h1 ⊢
      linarith
    have hξ_sq_le : ‖ξ‖ ^ 2 ≤ 2 * M_lip ^ 2 * (σ_fn s) ^ 2 + 2 * M_V ^ 2 * (ψ_fn s) ^ 2 := by
      have hn : ‖ξ‖ ≤ M_lip * σ_fn s + M_V * ψ_fn s := by
        calc ‖ξ‖ ≤ ‖w‖ + ‖F_int s‖ := norm_add_le _ _
          _ ≤ M_lip * σ_fn s + ψ_fn s * M_V := by
              refine add_le_add (hγ'_norm_le s hs) ?_
              dsimp [F_int]
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt hψ_pos)]
              exact mul_le_mul_of_nonneg_left (hV_le (γ s) (hK_fat_sub2 (hγ_in_fat s hs)))
                (le_of_lt hψ_pos)
          _ = M_lip * σ_fn s + M_V * ψ_fn s := by ring
      have hsq1 := pow_le_pow_left₀ (norm_nonneg ξ) hn 2
      have h_id : 2 * M_lip ^ 2 * (σ_fn s) ^ 2 + 2 * M_V ^ 2 * (ψ_fn s) ^ 2 -
          (M_lip * σ_fn s + M_V * ψ_fn s) ^ 2 = (M_lip * σ_fn s - M_V * ψ_fn s) ^ 2 := by ring
      have h_nn : 0 ≤ (M_lip * σ_fn s - M_V * ψ_fn s) ^ 2 := sq_nonneg _
      linarith only [hsq1, h_id, h_nn]
    have hσ_le_Θ : σ_fn s ≤ Θ_fn s := by
      dsimp [Θ_fn]; linarith [div_pos zero_lt_one h1ma_pos]
    have hφσ2 : φ_fn s * (σ_fn s) ^ 2 ≤ ψ_fn s * σ_fn s := by
      dsimp [ψ_fn]
      calc φ_fn s * (σ_fn s) ^ 2 = (φ_fn s * σ_fn s) * σ_fn s := by ring
        _ ≤ (φ_fn s * Θ_fn s) * σ_fn s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_le_Θ (le_of_lt hφ_pos)) hσ_nn
    have hφ_le1 : φ_fn s ≤ 1 := le_trans (hφ_le_δ s hs) hδ_le1
    have hg_err_le :
        dotProduct (fun α => ξ α) ((g4 (η s)).mulVec (fun α => ξ α)) -
        dotProduct (fun α => ξ α) ((g4 (γ s)).mulVec (fun α => ξ α)) ≤
        c_1 * ψ_fn s * σ_fn s + c_1 * (ψ_fn s) ^ 2 := by
      have habs := hg_quad_diff (γ s) (hK_fat_sub2 (hγ_in_fat s hs)) (η s) (hη_in_fat2 s hs) ξ
      calc dotProduct (fun α => ξ α) ((g4 (η s)).mulVec (fun α => ξ α)) -
           dotProduct (fun α => ξ α) ((g4 (γ s)).mulVec (fun α => ξ α))
          ≤ C_g * ((M_V / Λ_0) * φ_fn s) *
              (2 * M_lip ^ 2 * (σ_fn s) ^ 2 + 2 * M_V ^ 2 * (ψ_fn s) ^ 2) :=
            le_trans (le_abs_self _)
              (le_trans habs (mul_le_mul (mul_le_mul_of_nonneg_left (hη_dist_φ s hs) hC_g_nn)
                hξ_sq_le (sq_nonneg _) (mul_nonneg hC_g_nn (by positivity))))
        _ = ((2 * C_g * M_V * M_lip ^ 2) / Λ_0) * (φ_fn s * (σ_fn s) ^ 2) +
            ((2 * C_g * M_V ^ 3) / Λ_0) * (φ_fn s * (ψ_fn s) ^ 2) := by ring
        _ ≤ c_1 * (ψ_fn s * σ_fn s) + c_1 * (1 * (ψ_fn s) ^ 2) := by
            have hm := (div_le_iff₀ hc_1_pos).mp hΛ_0_lb_g
            have hcA : (2 * C_g * M_V * M_lip ^ 2) / Λ_0 ≤ c_1 := by
              rw [div_le_iff₀ hΛ_0_pos]
              have hposB : 0 ≤ 2 * C_g * M_V ^ 3 := by positivity
              linarith only [hm, hposB]
            have hcB : (2 * C_g * M_V ^ 3) / Λ_0 ≤ c_1 := by
              rw [div_le_iff₀ hΛ_0_pos]
              have hposA : 0 ≤ 2 * C_g * M_V * M_lip ^ 2 := by positivity
              linarith only [hm, hposA]
            exact add_le_add
              (mul_le_mul hcA hφσ2 (by positivity) (le_of_lt hc_1_pos))
              (mul_le_mul hcB (mul_le_mul_of_nonneg_right hφ_le1 (sq_nonneg _))
                (by positivity) (le_of_lt hc_1_pos))
        _ = _ := by ring
    have hε_term_le : ε₀ ^ 2 * (σ_fn s) ^ 2 ≤ c_1 * ψ_fn s * σ_fn s := by
      have hφ_lb : δ * Real.exp (- Λ_0 * T_max) ≤ φ_fn s := by
        dsimp [φ_fn]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hδ_pos)
        have hm := mul_le_mul_of_nonneg_left (hθ_le_Tmax s hs) (le_of_lt hΛ_0_pos)
        linarith only [hm]
      have hε_le_φ : ε₀ ^ 2 ≤ c_1 * φ_fn s :=
        le_trans hε₀_sq_le (by
          calc c_1 * δ * Real.exp (- Λ_0 * T_max)
              = c_1 * (δ * Real.exp (- Λ_0 * T_max)) := by ring
            _ ≤ c_1 * φ_fn s := mul_le_mul_of_nonneg_left hφ_lb (le_of_lt hc_1_pos))
      calc ε₀ ^ 2 * (σ_fn s) ^ 2
          ≤ (c_1 * φ_fn s) * (σ_fn s) ^ 2 := mul_le_mul_of_nonneg_right hε_le_φ (sq_nonneg _)
        _ = c_1 * (φ_fn s * (σ_fn s) ^ 2) := by ring
        _ ≤ c_1 * (ψ_fn s * σ_fn s) := mul_le_mul_of_nonneg_left hφσ2 (le_of_lt hc_1_pos)
        _ = c_1 * ψ_fn s * σ_fn s := by ring
    linarith only [hq_γ_le, hg_err_le, hε_term_le]
  -- Bound `|τ(η s) - τ(γ s)| ≤ C_τ * T_max * δ` for all `s ∈ Icc a 1`
  have hτ_diff_bd : ∀ s ∈ Icc a 1, |τ (η s) - τ (γ s)| ≤ C_τ * T_max * δ := by
    intro s hs
    let g_τ : ℝ → ℝ := fun r => τ (η r) - τ (γ r)
    have hg_τ_deriv : ∀ r ∈ Icc a 1,
        HasDerivWithinAt g_τ
          ((∑ α : Fin 4, pderivE4 α τ (η r) * derivWithin (fun u => η u α) (Icc a 1) r) - σ_fn r)
          (Icc a 1) r := by
      intro r hr
      have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_Icc.1 hr.1, hr.2⟩
      have hτ_dη : DifferentiableAt ℝ τ (η r) :=
        differentiableAt_of_contDiffOn hU (by decide) hτ_cd (hK_fat2_U (hη_in_fat2 r hr))
      have hdη := hη_deriv_a1 r hr
      have hcompη := hτ_dη.hasFDerivAt.comp_hasDerivWithinAt r hdη
      have hdecompη : fderiv ℝ τ (η r) (derivWithin γ (Icc 0 1) r + F_int r) =
          ∑ α : Fin 4, pderivE4 α τ (η r) * derivWithin (fun u => η u α) (Icc a 1) r := by
        let ξ_r := derivWithin γ (Icc 0 1) r + F_int r
        have hv : ξ_r = ∑ α : Fin 4, (ξ_r α) • basisE4 α := by
          ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
        change fderiv ℝ τ (η r) ξ_r = _
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, hη_coord_d r hr α]
        have hξc : ξ_r α = derivWithin (fun u => γ u α) (Icc 0 1) r + ψ_fn r * V_norm (γ r) α := by
          simp [ξ_r, F_int, (hγ_deriv_vec r hr01).2 α, smul_eq_mul]
        rw [hξc, mul_comm]; rfl
      rw [hdecompη] at hcompη
      exact hcompη.fun_sub ((hτγ_deriv r hr01).mono (Icc_subset_Icc_left ha_Icc.1))
    have hg_τ_slope_bd : ∀ r ∈ Icc a 1,
        |(∑ α : Fin 4, pderivE4 α τ (η r) * derivWithin (fun u => η u α) (Icc a 1) r) - σ_fn r| ≤
        C_τ * δ * Θ_fn r := by
      intro r hr
      have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_Icc.1 hr.1, hr.2⟩
      simp_rw [hη_coord_d r hr]
      have hsplit :
          (∑ α : Fin 4, pderivE4 α τ (η r) *
            (derivWithin (fun u => γ u α) (Icc 0 1) r + ψ_fn r * V_norm (γ r) α)) - σ_fn r =
          (∑ α : Fin 4, (pderivE4 α τ (η r) - pderivE4 α τ (γ r)) *
            derivWithin (fun u => γ u α) (Icc 0 1) r) +
          ψ_fn r * (∑ α : Fin 4, pderivE4 α τ (η r) * V_norm (γ r) α) := by
        dsimp [σ_fn]; simp only [Fin.sum_univ_four]; ring
      rw [hsplit]
      have h1 : |∑ α : Fin 4, (pderivE4 α τ (η r) - pderivE4 α τ (γ r)) *
            derivWithin (fun u => γ u α) (Icc 0 1) r| ≤
          L_dτ * M_V * M_lip * ψ_fn r := by
        have herr := hdτ_vec_diff (γ r) (hK_fat_sub2 (hγ_in_fat r hr)) (η r) (hη_in_fat2 r hr)
          (derivWithin γ (Icc 0 1) r)
        have hc : ∀ α : Fin 4, derivWithin (fun u => γ u α) (Icc 0 1) r = derivWithin γ (Icc 0 1) r α :=
          fun α => ((hγ_deriv_vec r hr01).2 α).symm
        simp_rw [hc]
        have hσ_le_Θ : σ_fn r ≤ Θ_fn r := by dsimp [Θ_fn]; linarith [div_pos zero_lt_one h1ma_pos]
        have hφ_pos : 0 < φ_fn r := by dsimp [φ_fn]; positivity
        calc |∑ α : Fin 4, (pderivE4 α τ (η r) - pderivE4 α τ (γ r)) * derivWithin γ (Icc 0 1) r α|
            ≤ L_dτ * ((M_V / Λ_0) * φ_fn r) * (M_lip * σ_fn r) :=
              le_trans herr (mul_le_mul (mul_le_mul_of_nonneg_left (hη_dist_φ r hr) hL_dτ_nn)
                (hγ'_norm_le r hr) (norm_nonneg _) (by positivity))
          _ ≤ L_dτ * (M_V * φ_fn r) * (M_lip * Θ_fn r) := by
              have hdiv_le : M_V / Λ_0 ≤ M_V := div_le_self (le_of_lt hM_V_pos) hΛ_0_ge1
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hφ_pos)) hL_dτ_nn)
                (mul_le_mul_of_nonneg_left hσ_le_Θ (le_trans zero_le_one hM_lip_ge1))
                (mul_nonneg (le_trans zero_le_one hM_lip_ge1) (hγ_fut r hr01))
                (by positivity)
          _ = L_dτ * M_V * M_lip * ψ_fn r := by dsimp [ψ_fn]; ring
      have h2 : |ψ_fn r * (∑ α : Fin 4, pderivE4 α τ (η r) * V_norm (γ r) α)| ≤
          M_dτ * M_V * ψ_fn r := by
        have hψ_pos : 0 < ψ_fn r := mul_pos (by dsimp [φ_fn]; positivity) (hΘ_pos r hr)
        rw [abs_mul, abs_of_pos hψ_pos]
        have hsum_bd : |∑ α : Fin 4, pderivE4 α τ (η r) * V_norm (γ r) α| ≤ M_dτ * M_V := by
          calc |∑ α : Fin 4, pderivE4 α τ (η r) * V_norm (γ r) α|
              ≤ ∑ α : Fin 4, |pderivE4 α τ (η r)| * ‖V_norm (γ r)‖ := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (V_norm (γ r)) α)
                  (abs_nonneg _)
            _ = (∑ α : Fin 4, |pderivE4 α τ (η r)|) * ‖V_norm (γ r)‖ := (Finset.sum_mul _ _ _).symm
            _ ≤ M_dτ * M_V := mul_le_mul (hdτ_sum_le (η r) (hη_in_fat2 r hr))
                (hV_le (γ r) (hK_fat_sub2 (hγ_in_fat r hr))) (norm_nonneg _)
                (le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  (hdτ_sum_le (η r) (hη_in_fat2 r hr)))
        calc ψ_fn r * |∑ α : Fin 4, pderivE4 α τ (η r) * V_norm (γ r) α|
            ≤ ψ_fn r * (M_dτ * M_V) := mul_le_mul_of_nonneg_left hsum_bd (le_of_lt hψ_pos)
          _ = M_dτ * M_V * ψ_fn r := by ring
      have hψ_le_δΘ : ψ_fn r ≤ δ * Θ_fn r :=
        mul_le_mul_of_nonneg_right (hφ_le_δ r hr) (le_of_lt (hΘ_pos r hr))
      calc _ ≤ L_dτ * M_V * M_lip * ψ_fn r + M_dτ * M_V * ψ_fn r :=
            le_trans (abs_add_le _ _) (add_le_add h1 h2)
        _ = (L_dτ * M_V * M_lip + M_dτ * M_V) * ψ_fn r := by ring
        _ ≤ C_τ * ψ_fn r :=
            mul_le_mul_of_nonneg_right hC_τ_ge
              (le_of_lt (mul_pos (by dsimp [φ_fn]; positivity) (hΘ_pos r hr)))
        _ ≤ C_τ * (δ * Θ_fn r) := mul_le_mul_of_nonneg_left hψ_le_δΘ (le_of_lt hC_τ_pos)
        _ = C_τ * δ * Θ_fn r := by ring
    by_cases hs1 : s < 1
    · let h_plus : ℝ → ℝ := fun r => g_τ r + C_τ * δ * θ_fn r
      let h_minus : ℝ → ℝ := fun r => g_τ r - C_τ * δ * θ_fn r
      have hh_plus_mono : MonotoneOn h_plus (Icc s 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s 1)
          (fun r hr => ((hg_τ_deriv r ⟨le_trans hs.1 hr.1, hr.2⟩).fun_add
            ((hθ_deriv_a1 r ⟨le_trans hs.1 hr.1, hr.2⟩).const_mul (C_τ * δ))).continuousWithinAt.mono
              (Icc_subset_Icc_left hs.1))
          (fun r hr => by
            rw [interior_Icc] at hr
            have hra : r ∈ Ioo a 1 := ⟨lt_of_le_of_lt hs.1 hr.1, hr.2⟩
            exact (((hg_τ_deriv r (Ioo_subset_Icc_self hra)).fun_add
              ((hθ_deriv_a1 r (Ioo_subset_Icc_self hra)).const_mul (C_τ * δ))).hasDerivAt
                (Icc_mem_nhds hra.1 hra.2)).differentiableAt.differentiableWithinAt)
          fun r hr => ?_
        rw [interior_Icc] at hr
        have hra : r ∈ Ioo a 1 := ⟨lt_of_le_of_lt hs.1 hr.1, hr.2⟩
        have hd := (((hg_τ_deriv r (Ioo_subset_Icc_self hra)).fun_add
          ((hθ_deriv_a1 r (Ioo_subset_Icc_self hra)).const_mul (C_τ * δ))).hasDerivAt
            (Icc_mem_nhds hra.1 hra.2)).deriv
        rw [hd]
        linarith [(abs_le.mp (hg_τ_slope_bd r (Ioo_subset_Icc_self hra))).1]
      have hh_minus_anti : AntitoneOn h_minus (Icc s 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s 1)
          (fun r hr => ((hg_τ_deriv r ⟨le_trans hs.1 hr.1, hr.2⟩).fun_sub
            ((hθ_deriv_a1 r ⟨le_trans hs.1 hr.1, hr.2⟩).const_mul (C_τ * δ))).continuousWithinAt.mono
              (Icc_subset_Icc_left hs.1))
          (fun r hr => by
            rw [interior_Icc] at hr
            have hra : r ∈ Ioo a 1 := ⟨lt_of_le_of_lt hs.1 hr.1, hr.2⟩
            exact (((hg_τ_deriv r (Ioo_subset_Icc_self hra)).fun_sub
              ((hθ_deriv_a1 r (Ioo_subset_Icc_self hra)).const_mul (C_τ * δ))).hasDerivAt
                (Icc_mem_nhds hra.1 hra.2)).differentiableAt.differentiableWithinAt)
          fun r hr => ?_
        rw [interior_Icc] at hr
        have hra : r ∈ Ioo a 1 := ⟨lt_of_le_of_lt hs.1 hr.1, hr.2⟩
        have hd := (((hg_τ_deriv r (Ioo_subset_Icc_self hra)).fun_sub
          ((hθ_deriv_a1 r (Ioo_subset_Icc_self hra)).const_mul (C_τ * δ))).hasDerivAt
            (Icc_mem_nhds hra.1 hra.2)).deriv
        rw [hd]
        linarith [(abs_le.mp (hg_τ_slope_bd r (Ioo_subset_Icc_self hra))).2]
      have hg1 : g_τ 1 = 0 := by dsimp [g_τ]; rw [hη1, hγ1, sub_self]
      have hle1 := hh_plus_mono ⟨le_rfl, le_of_lt hs1⟩ ⟨le_of_lt hs1, le_rfl⟩ (le_of_lt hs1)
      have hle2 := hh_minus_anti ⟨le_rfl, le_of_lt hs1⟩ ⟨le_of_lt hs1, le_rfl⟩ (le_of_lt hs1)
      dsimp [h_plus, h_minus] at hle1 hle2
      rw [hg1, zero_add] at hle1
      rw [hg1, zero_sub] at hle2
      have hθ_diff_le : θ_fn 1 - θ_fn s ≤ T_max := by
        linarith [hθ1_le, hθ_nonneg s hs]
      have hprod_le : C_τ * δ * (θ_fn 1 - θ_fn s) ≤ C_τ * T_max * δ := by
        calc C_τ * δ * (θ_fn 1 - θ_fn s) ≤ C_τ * δ * T_max :=
              mul_le_mul_of_nonneg_left hθ_diff_le (by positivity)
          _ = C_τ * T_max * δ := by ring
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hse1 : s = 1 := le_antisymm hs.2 (le_of_not_gt hs1)
      rw [hse1, hη1, hγ1, sub_self, abs_zero]
      positivity
  exact ⟨h1ma_pos, hτa_nn, hσ_cont, hγ_deriv_vec, hτγ_deriv, hγ'_norm_le,
    η, hη1, hη_cd1, hη_in_fat2, hη_dist_δ, hτ_diff_bd, hη_fut_a1, hη_causal_a1⟩

/-- **Compactness of `ε₀`-Widened Past Causal Diamond**:
For every `p_star ∈ U` with `0 < τ p_star`, there exist a compact `K_fat ⊆ U` and `ε₀ > 0` such
that every `C¹` `ε₀`-wide future-directed curve `γ : [0, 1] → U` with `0 ≤ τ(γ 0)` and
`γ 1 = p_star` remains entirely inside `K_fat`. -/
lemma exists_widened_past_diamond_compact4
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {SigmaSlice : Set SpacetimePt4}
    (hzero_set : {q ∈ U | τ q = 0} = SigmaSlice)
    (hcauchy : IsCauchyHypersurface4 g4 U
      (fun p μ => - ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) SigmaSlice)
    (hcompact_diamond : ∀ p_s ∈ U,
      ∃ K : Set SpacetimePt4, IsCompact K ∧ K ⊆ U ∧
        ∀ (γ : ℝ → SpacetimePt4) (a b : ℝ), a ≤ b →
          ContDiffOn ℝ 1 γ (Icc a b) →
          MapsTo γ (Icc a b) U →
          ((γ a ∈ SigmaSlice ∧ γ b = p_s) ∨ (γ a = p_s ∧ γ b ∈ SigmaSlice)) →
          (∀ s ∈ Icc a b,
            0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc a b) s) →
          (∀ s ∈ Icc a b,
            dotProduct (fun α => derivWithin (fun r => γ r α) (Icc a b) s)
              ((g4 (γ s)).mulVec (fun α => derivWithin (fun r => γ r α) (Icc a b) s)) ≤ 0) →
          ∀ s ∈ Icc a b, γ s ∈ K)
    {p_star : SpacetimePt4} (hp_star : p_star ∈ U) (hτ_pos : 0 < τ p_star) :
    ∃ (K_fat : Set SpacetimePt4) (ε₀ : ℝ),
      IsCompact K_fat ∧ K_fat ⊆ U ∧ 0 < ε₀ ∧
      ∀ γ : ℝ → SpacetimePt4,
        ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) →
        MapsTo γ (Icc (0 : ℝ) 1) U →
        0 ≤ τ (γ 0) →
        γ 1 = p_star →
        (∀ s ∈ Icc (0 : ℝ) 1,
          0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s) →
        (∀ s ∈ Icc (0 : ℝ) 1,
          dotProduct (fun α => derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s)
            ((g4 (γ s)).mulVec (fun α => derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s)) ≤
          ε₀ ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s) ^ 2) →
        ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K_fat := by
  let V_norm := normalizedTimeVec4 g4 τ
  obtain ⟨hV_cd2, hV_dτ, hV_g, hV_norm, _⟩ :=
    normalizedTimeVec4_props hU hg4 hlor hτ_cd htimelike
  have hV_cd1 : ContDiffOn ℝ 1 V_norm U := hV_cd2.of_le (by decide)
  obtain ⟨K_star, hK_star_cpt, hK_star_U, hK_star_prop⟩ := hcompact_diamond p_star hp_star
  -- Verify `p_star ∈ K_star` via its own `V_norm` trajectory from `SigmaSlice`
  have hp_star_in_K : p_star ∈ K_star := by
    obtain ⟨hneg_dom, hhit_slice, _⟩ :=
      mem_odeMaxDomain_neg_tau_and_hit_slice hU hg4 hlor hτ_cd htimelike hzero_set hcauchy hp_star
    obtain ⟨_, h0_dom, hconv_dom, hc0, hc_d, _⟩ := odeMaxTraj4_props hU hV_cd1 hp_star
    let c_p := odeMaxTraj4 V_norm U p_star
    have hIcc_sub : Icc (- τ p_star) 0 ⊆ odeMaxDomain4 V_norm U p_star :=
      hconv_dom.ordConnected.out hneg_dom h0_dom
    have hc_cd1 : ContDiffOn ℝ 1 c_p (Icc (- τ p_star) 0) :=
      ((contDiffOn_two_odeMaxTraj4 hU hV_cd2 hp_star).of_le (by decide)).mono hIcc_sub
    have hud : UniqueDiffOn ℝ (Icc (- τ p_star) 0) := uniqueDiffOn_Icc (by linarith)
    have hc_coord_d : ∀ s ∈ Icc (- τ p_star) 0, ∀ α : Fin 4,
        derivWithin (fun r => c_p r α) (Icc (- τ p_star) 0) s = V_norm (c_p s) α := by
      intro s hs α
      have hd := (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        (hc_d s (hIcc_sub hs)).2
      exact hd.hasDerivWithinAt.derivWithin (hud s hs)
    have hmem := hK_star_prop c_p (- τ p_star) 0 (by linarith) hc_cd1
      (fun s hs => (hc_d s (hIcc_sub hs)).1)
      (Or.inl ⟨hhit_slice, hc0⟩)
      (fun s hs => by
        simp_rw [hc_coord_d s hs]
        rw [hV_dτ (c_p s) (hc_d s (hIcc_sub hs)).1]
        exact zero_le_one)
      (fun s hs => by
        simp_rw [hc_coord_d s hs]
        rw [hV_norm (c_p s) (hc_d s (hIcc_sub hs)).1]
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      0 ⟨by linarith, le_rfl⟩
    change odeMaxTraj4 V_norm U p_star 0 ∈ K_star at hmem
    rwa [hc0] at hmem
  have hK_star_ne : K_star.Nonempty := ⟨p_star, hp_star_in_K⟩
  obtain ⟨r_margin, hr_margin_pos, hK_fat_cpt, hK_fat2_cpt, hK_fat2_U⟩ :=
    exists_compact_thickening_subset_open4 hU hK_star_cpt hK_star_U
  let K_fat : Set SpacetimePt4 := {z | ∃ y ∈ K_star, dist z y ≤ r_margin}
  let K_fat2 : Set SpacetimePt4 := {z | ∃ y ∈ K_star, dist z y ≤ 2 * r_margin}
  have hK_fat_sub2 : K_fat ⊆ K_fat2 := fun z ⟨y, hy, hd⟩ => ⟨y, hy, by linarith⟩
  have hK_fat_U : K_fat ⊆ U := subset_trans hK_fat_sub2 hK_fat2_U
  have hinfDist_iff_fat : ∀ z : SpacetimePt4, z ∈ K_fat ↔ Metric.infDist z K_star ≤ r_margin := by
    intro z
    obtain ⟨y₀, hy₀, heq⟩ := hK_star_cpt.exists_infDist_eq_dist hK_star_ne z
    constructor
    · rintro ⟨y, hy, hzy⟩
      calc Metric.infDist z K_star ≤ Metric.infDist y K_star + dist z y :=
            Metric.infDist_le_infDist_add_dist
        _ = 0 + dist z y := by rw [Metric.infDist_zero_of_mem hy]
        _ ≤ r_margin := by linarith
    · intro hle
      exact ⟨y₀, hy₀, by linarith⟩
  have hinfDist_mem_fat2 : ∀ z : SpacetimePt4,
      Metric.infDist z K_star ≤ 2 * r_margin → z ∈ K_fat2 := by
    intro z hle
    obtain ⟨y₀, hy₀, heq⟩ := hK_star_cpt.exists_infDist_eq_dist hK_star_ne z
    exact ⟨y₀, hy₀, by linarith⟩
  obtain ⟨M_lip, hM_lip_ge1, hM_lip_bd⟩ :=
    exists_observer_wide_norm_bound_compact4 hU hg4 hlor hτ_cd htimelike hK_fat_cpt hK_fat_U
  -- Uniform bounds on `K_fat2`
  have hK_fat2_ne : K_fat2.Nonempty := ⟨p_star, p_star, hp_star_in_K, by simp [le_of_lt hr_margin_pos]⟩
  have hginv3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => (g4 p)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg4 fun p hp => ne_of_lt (hlor.det_neg p hp)
  have hdτ2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (pderivE4 α τ) U :=
    fun α => contDiffOn_pderivE4 hU (n := 2) hτ_cd α
  have hS_cont2 : ContinuousOn
      (fun p => - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p) K_fat2 :=
    ((ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
      (((hginv3 α β).of_le (by decide)).mul (hdτ2 α)).mul (hdτ2 β)).neg.continuousOn).mono hK_fat2_U
  obtain ⟨p_maxS, hp_maxS_mem, hp_maxS⟩ := hK_fat2_cpt.exists_isMaxOn hK_fat2_ne hS_cont2
  let S_max_K : ℝ := - ∑ α : Fin 4, ∑ β : Fin 4,
    (g4 p_maxS)⁻¹ α β * pderivE4 α τ p_maxS * pderivE4 β τ p_maxS
  have hS_max_pos : 0 < S_max_K := neg_pos.mpr (htimelike p_maxS (hK_fat2_U hp_maxS_mem))
  let c_1 : ℝ := 1 / S_max_K
  have hc_1_pos : 0 < c_1 := div_pos zero_lt_one hS_max_pos
  have hc_1_le : ∀ q ∈ K_fat2, c_1 ≤ 1 / (timeGradNorm4 g4 τ q) ^ 2 := by
    intro q hq
    have hSq_pos : 0 < - ∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * pderivE4 α τ q * pderivE4 β τ q :=
      neg_pos.mpr (htimelike q (hK_fat2_U hq))
    dsimp [c_1, timeGradNorm4]
    rw [Real.sq_sqrt (le_of_lt hSq_pos)]
    exact div_le_div_of_nonneg_left zero_le_one hSq_pos (hp_maxS hq)
  obtain ⟨M_V0, hM_V0⟩ := hK_fat2_cpt.exists_bound_of_continuousOn (hV_cd1.continuousOn.mono hK_fat2_U)
  let M_V : ℝ := max 1 M_V0
  have hM_V_ge1 : 1 ≤ M_V := le_max_left _ _
  have hM_V_pos : 0 < M_V := lt_of_lt_of_le zero_lt_one hM_V_ge1
  have hV_le : ∀ q ∈ K_fat2, ‖V_norm q‖ ≤ M_V :=
    fun q hq => le_trans (hM_V0 q hq) (le_max_right _ _)
  have hg_lip_ex : ∀ α β : Fin 4, ∃ K_g : ℝ≥0,
      LipschitzOnWith K_g (fun q => g4 q α β) K_fat2 :=
    fun α β => exists_lipschitzOnWith_compact_of_contDiffOn hU ((hg4 α β).of_le (by decide))
      hK_fat2_cpt hK_fat2_U
  choose K_g hK_g using hg_lip_ex
  let C_g : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, (K_g α β : ℝ)
  have hC_g_nn : 0 ≤ C_g := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hg_quad_diff : ∀ q₁ ∈ K_fat2, ∀ q₂ ∈ K_fat2, ∀ ξ : SpacetimePt4,
      |dotProduct (fun α => ξ α) ((g4 q₂).mulVec (fun α => ξ α)) -
       dotProduct (fun α => ξ α) ((g4 q₁).mulVec (fun α => ξ α))| ≤
      C_g * ‖q₂ - q₁‖ * ‖ξ‖ ^ 2 := by
    intro q₁ hq₁ q₂ hq₂ ξ
    have h1 :
        dotProduct (fun α => ξ α) ((g4 q₂).mulVec (fun α => ξ α)) -
        dotProduct (fun α => ξ α) ((g4 q₁).mulVec (fun α => ξ α)) =
        ∑ α : Fin 4, ∑ β : Fin 4, (g4 q₂ α β - g4 q₁ α β) * ξ α * ξ β := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    rw [h1]
    calc |∑ α : Fin 4, ∑ β : Fin 4, (g4 q₂ α β - g4 q₁ α β) * ξ α * ξ β|
        ≤ ∑ α : Fin 4, ∑ β : Fin 4, |(g4 q₂ α β - g4 q₁ α β) * ξ α * ξ β| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : Fin 4, ∑ β : Fin 4, ((K_g α β : ℝ) * ‖q₂ - q₁‖) * ‖ξ‖ * ‖ξ‖ := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          rw [abs_mul, abs_mul]
          have hd : |g4 q₂ α β - g4 q₁ α β| ≤ (K_g α β : ℝ) * ‖q₂ - q₁‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using (hK_g α β).dist_le_mul q₂ hq₂ q₁ hq₁
          have hξα : |ξ α| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ α
          have hξβ : |ξ β| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ β
          exact mul_le_mul (mul_le_mul hd hξα (abs_nonneg _) (by positivity))
            hξβ (abs_nonneg _) (by positivity)
      _ = C_g * ‖q₂ - q₁‖ * ‖ξ‖ ^ 2 := by
          dsimp [C_g]; simp only [Fin.sum_univ_four]; ring
  have hdτ_lip_ex : ∀ α : Fin 4, ∃ K_d : ℝ≥0,
      LipschitzOnWith K_d (pderivE4 α τ) K_fat2 :=
    fun α => exists_lipschitzOnWith_compact_of_contDiffOn hU ((hdτ2 α).of_le (by decide))
      hK_fat2_cpt hK_fat2_U
  choose K_dτ hK_dτ using hdτ_lip_ex
  let L_dτ : ℝ := ∑ α : Fin 4, (K_dτ α : ℝ)
  have hL_dτ_nn : 0 ≤ L_dτ := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hdτ_vec_diff : ∀ q₁ ∈ K_fat2, ∀ q₂ ∈ K_fat2, ∀ ξ : SpacetimePt4,
      |∑ α : Fin 4, (pderivE4 α τ q₂ - pderivE4 α τ q₁) * ξ α| ≤
      L_dτ * ‖q₂ - q₁‖ * ‖ξ‖ := by
    intro q₁ hq₁ q₂ hq₂ ξ
    calc |∑ α : Fin 4, (pderivE4 α τ q₂ - pderivE4 α τ q₁) * ξ α|
        ≤ ∑ α : Fin 4, |(pderivE4 α τ q₂ - pderivE4 α τ q₁) * ξ α| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : Fin 4, ((K_dτ α : ℝ) * ‖q₂ - q₁‖) * ‖ξ‖ := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [abs_mul]
          have hd : |pderivE4 α τ q₂ - pderivE4 α τ q₁| ≤ (K_dτ α : ℝ) * ‖q₂ - q₁‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using (hK_dτ α).dist_le_mul q₂ hq₂ q₁ hq₁
          have hξα : |ξ α| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ α
          exact mul_le_mul hd hξα (abs_nonneg _) (by positivity)
      _ = L_dτ * ‖q₂ - q₁‖ * ‖ξ‖ := by
          dsimp [L_dτ]; simp only [Fin.sum_univ_four]; ring
  obtain ⟨M_dτ0, hM_dτ0⟩ := hK_fat2_cpt.exists_bound_of_continuousOn
    (continuousOn_finsetSum Finset.univ fun α _ => ((hdτ2 α).continuousOn.mono hK_fat2_U).abs)
  let M_dτ : ℝ := max 1 M_dτ0
  have hM_dτ_ge1 : 1 ≤ M_dτ := le_max_left _ _
  have hdτ_sum_le : ∀ q ∈ K_fat2, ∑ α : Fin 4, |pderivE4 α τ q| ≤ M_dτ := by
    intro q hq
    have h1 := hM_dτ0 q hq
    rw [Real.norm_eq_abs] at h1
    exact le_trans (le_abs_self _) (le_trans h1 (le_max_right _ _))
  let T_max : ℝ := τ p_star + 1
  have hT_max_pos : 0 < T_max := by dsimp [T_max]; linarith
  let Λ_0 : ℝ :=
    (2 * C_g * M_V * M_lip ^ 2 + 2 * C_g * M_V ^ 3) / c_1 +
    4 * (L_dτ + 1) * M_V * (M_lip + M_V) + 1
  have hΛ_0_ge1 : 1 ≤ Λ_0 := by
    dsimp [Λ_0]
    have h1 : 0 ≤ (2 * C_g * M_V * M_lip ^ 2 + 2 * C_g * M_V ^ 3) / c_1 := by positivity
    have h2 : 0 ≤ 4 * (L_dτ + 1) * M_V * (M_lip + M_V) := by positivity
    linarith
  have hΛ_0_pos : 0 < Λ_0 := lt_of_lt_of_le zero_lt_one hΛ_0_ge1
  have hΛ_0_lb_dτ : 4 * (L_dτ + 1) * M_V * (M_lip + M_V) ≤ Λ_0 := by
    dsimp [Λ_0]
    have : 0 ≤ (2 * C_g * M_V * M_lip ^ 2 + 2 * C_g * M_V ^ 3) / c_1 := by positivity
    linarith only [this]
  have hΛ_0_lb_g : (2 * C_g * M_V * M_lip ^ 2 + 2 * C_g * M_V ^ 3) / c_1 ≤ Λ_0 := by
    dsimp [Λ_0]
    have : 0 ≤ 4 * (L_dτ + 1) * M_V * (M_lip + M_V) := by positivity
    linarith only [this]
  let C_τ : ℝ := L_dτ * M_V * M_lip + M_dτ * M_V + 1
  have hC_τ_pos : 0 < C_τ := by dsimp [C_τ]; positivity
  have hC_τ_ge : L_dτ * M_V * M_lip + M_dτ * M_V ≤ C_τ := by dsimp [C_τ]; linarith only
  let δ : ℝ := min 1 (r_margin / (4 * (M_V + M_lip * C_τ * T_max + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hr_margin_pos (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_margin : δ * (M_V + M_lip * C_τ * T_max + 1) ≤ r_margin / 4 := by
    have hle : δ ≤ r_margin / (4 * (M_V + M_lip * C_τ * T_max + 1)) := min_le_right _ _
    have hm := (le_div_iff₀ (by positivity : 0 < 4 * (M_V + M_lip * C_τ * T_max + 1))).mp hle
    linarith only [hm]
  let ε₀ : ℝ := min 1 (Real.sqrt (c_1 * δ * Real.exp (- Λ_0 * T_max)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_sq_le : ε₀ ^ 2 ≤ c_1 * δ * Real.exp (- Λ_0 * T_max) := by
    have h1 : ε₀ ≤ Real.sqrt (c_1 * δ * Real.exp (- Λ_0 * T_max)) := min_le_right _ _
    have h2 := pow_le_pow_left₀ (le_of_lt hε₀_pos) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  refine ⟨K_fat, ε₀, hK_fat_cpt, hK_fat_U, hε₀_pos,
    fun γ hγ_cd hγ_U hτ0_nn hγ1 hγ_fut hγ_wide => ?_⟩
  by_contra hnot_all
  simp only [not_forall] at hnot_all
  obtain ⟨s_out, hs_out_mem, hs_out_not⟩ := hnot_all
  have hd_out : r_margin < Metric.infDist (γ s_out) K_star :=
    lt_of_not_ge fun hle => hs_out_not ((hinfDist_iff_fat (γ s_out)).mpr hle)
  let d_fn : ℝ → ℝ := fun s => Metric.infDist (γ s) K_star
  have hd_cont : ContinuousOn d_fn (Icc (0 : ℝ) 1) :=
    (Metric.continuous_infDist_pt K_star).comp_continuousOn hγ_cd.continuousOn
  let d_proj : ℝ → ℝ := fun s => d_fn (projIcc (0 : ℝ) 1 zero_le_one s)
  have hd_proj_cont : Continuous d_proj := by
    have h1 : Continuous fun s : ℝ => γ (projIcc (0 : ℝ) 1 zero_le_one s) :=
      hγ_cd.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
    exact (Metric.continuous_infDist_pt K_star).comp h1
  let S_exit : Set ℝ := Icc (0 : ℝ) 1 ∩ d_proj ⁻¹' Ici r_margin
  have hS_exit_cpt : IsCompact S_exit :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hd_proj_cont)
  have hS_exit_ne : S_exit.Nonempty := ⟨s_out, hs_out_mem, by
    change r_margin ≤ d_fn (projIcc (0 : ℝ) 1 zero_le_one s_out)
    rw [projIcc_of_mem zero_le_one hs_out_mem]
    exact le_of_lt hd_out⟩
  let a : ℝ := sSup S_exit
  have ha_mem_S : a ∈ S_exit := hS_exit_cpt.sSup_mem hS_exit_ne
  have ha_Icc : a ∈ Icc (0 : ℝ) 1 := ha_mem_S.1
  have ha_ge_rm : r_margin ≤ d_fn a := by
    have h := ha_mem_S.2
    change r_margin ≤ d_fn (projIcc (0 : ℝ) 1 zero_le_one a) at h
    rwa [projIcc_of_mem zero_le_one ha_Icc] at h
  have hd1_zero : d_fn 1 = 0 := by
    dsimp [d_fn]; rw [hγ1]; exact Metric.infDist_zero_of_mem hp_star_in_K
  have ha_lt1 : a < 1 := by
    refine lt_of_le_of_ne ha_Icc.2 ?_
    intro ha1
    rw [ha1, hd1_zero] at ha_ge_rm
    linarith
  have hd_a_eq : d_fn a = r_margin := by
    refine le_antisymm ?_ ha_ge_rm
    by_contra hgt
    have hlt_rm : r_margin < d_fn a := lt_of_not_ge hgt
    have hrm_mem : r_margin ∈ Icc (d_fn 1) (d_fn a) := ⟨by rw [hd1_zero]; positivity, le_of_lt hlt_rm⟩
    obtain ⟨s₁, hs₁_Icc, hs₁_eq⟩ := intermediate_value_Icc' (le_of_lt ha_lt1)
      (hd_cont.mono (Icc_subset_Icc_left ha_Icc.1)) hrm_mem
    have hs₁_gt_a : a < s₁ := by
      refine lt_of_le_of_ne hs₁_Icc.1 ?_
      intro hsa; rw [← hsa] at hs₁_eq; linarith
    have hs₁_S : s₁ ∈ S_exit := ⟨⟨le_trans ha_Icc.1 hs₁_Icc.1, hs₁_Icc.2⟩, by
      change r_margin ≤ d_fn (projIcc (0 : ℝ) 1 zero_le_one s₁)
      rw [projIcc_of_mem zero_le_one ⟨le_trans ha_Icc.1 hs₁_Icc.1, hs₁_Icc.2⟩, hs₁_eq]⟩
    have hle_a : s₁ ≤ a := le_csSup hS_exit_cpt.bddAbove hs₁_S
    linarith
  have hγ_in_fat : ∀ s ∈ Icc a 1, γ s ∈ K_fat := by
    intro s hs
    rw [hinfDist_iff_fat]
    by_contra hgt
    have hlt_rm : r_margin < d_fn s := lt_of_not_ge hgt
    have hs_gt_a : a < s := by
      refine lt_of_le_of_ne hs.1 ?_
      intro hsa; rw [← hsa, hd_a_eq] at hlt_rm; exact lt_irrefl _ hlt_rm
    have hs_S : s ∈ S_exit := ⟨⟨le_trans ha_Icc.1 hs.1, hs.2⟩, by
      change r_margin ≤ d_fn (projIcc (0 : ℝ) 1 zero_le_one s)
      rw [projIcc_of_mem zero_le_one ⟨le_trans ha_Icc.1 hs.1, hs.2⟩]
      exact le_of_lt hlt_rm⟩
    have hle_a : s ≤ a := le_csSup hS_exit_cpt.bddAbove hs_S
    linarith
  have hud01 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let σ_fn : ℝ → ℝ := fun s =>
    ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s
  obtain ⟨h1ma_pos, hτa_nn, hσ_cont, hγ_deriv_vec, hτγ_deriv, hγ'_norm_le,
      η, hη1, hη_cd1, hη_in_fat2, hη_dist_δ, hτ_diff_bd, hη_fut_a1, hη_causal_a1⟩ :=
    exists_carleman_perturbed_tail_in_fat2 hU hlor hτ_cd hV_cd1 hV_dτ hV_g hV_norm
      hK_fat_sub2 hK_fat2_U hr_margin_pos hinfDist_iff_fat hinfDist_mem_fat2
      hM_lip_ge1 hM_lip_bd hc_1_pos hc_1_le hM_V_ge1 hM_V_pos hV_le
      hC_g_nn hg_quad_diff hL_dτ_nn hdτ_vec_diff hdτ_sum_le
      hT_max_pos rfl hΛ_0_ge1 hΛ_0_pos hΛ_0_lb_dτ hΛ_0_lb_g
      hC_τ_pos hC_τ_ge hδ_pos hδ_le1 hδ_margin
      hε₀_pos hε₀_le1 hε₀_sq_le ha_Icc ha_lt1 hγ_cd hγ_U hτ0_nn hγ1 hγ_fut hγ_wide hγ_in_fat
  -- Split on `τ (η a) ≤ 0` vs `0 < τ (η a)` to hit `SigmaSlice` and contradict `d_fn a = r_margin`
  by_cases hτηa : τ (η a) ≤ 0
  · have h0_mem_τ : (0 : ℝ) ∈ Icc (τ (η a)) (τ (η 1)) := ⟨hτηa, by rw [hη1]; exact le_of_lt hτ_pos⟩
    have hτη_cont : ContinuousOn (fun s => τ (η s)) (Icc a 1) :=
      hτ_cd.continuousOn.comp hη_cd1.continuousOn (fun s hs => hK_fat2_U (hη_in_fat2 s hs))
    obtain ⟨s_star, hs_star_mem, hs_star_zero⟩ :=
      intermediate_value_Icc (le_of_lt ha_lt1) hτη_cont h0_mem_τ
    dsimp at hs_star_zero
    have hη_star_slice : η s_star ∈ SigmaSlice := by
      rw [← hzero_set]
      exact ⟨hK_fat2_U (hη_in_fat2 s_star hs_star_mem), hs_star_zero⟩
    have hsub_s : Icc s_star 1 ⊆ Icc a 1 := Icc_subset_Icc_left hs_star_mem.1
    have hderiv_sub : ∀ s ∈ Icc s_star 1, ∀ α : Fin 4,
        derivWithin (fun r => η r α) (Icc s_star 1) s =
          derivWithin (fun r => η r α) (Icc a 1) s := by
      intro s hs α
      by_cases hlt1 : s_star < 1
      · have hud_s : UniqueDiffOn ℝ (Icc s_star 1) := uniqueDiffOn_Icc hlt1
        have hηc : ContDiffOn ℝ 1 (fun r => η r α) (Icc a 1) :=
          ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hη_cd1
        exact (((hηc.differentiableOn one_ne_zero s (hsub_s hs)).hasDerivWithinAt).mono hsub_s).derivWithin
          (hud_s s hs)
      · exfalso
        have hse : s_star = 1 := le_antisymm hs_star_mem.2 (le_of_not_gt hlt1)
        rw [hse, hη1] at hs_star_zero
        linarith
    have hη_star_in_K : η s_star ∈ K_star :=
      hK_star_prop η s_star 1 hs_star_mem.2 (hη_cd1.mono hsub_s)
        (fun s hs => hK_fat2_U (hη_in_fat2 s (hsub_s hs)))
        (Or.inl ⟨hη_star_slice, hη1⟩)
        (fun s hs => by simp_rw [hderiv_sub s hs]; exact hη_fut_a1 s (hsub_s hs))
        (fun s hs => by simp_rw [hderiv_sub s hs]; exact hη_causal_a1 s (hsub_s hs))
        s_star ⟨le_rfl, hs_star_mem.2⟩
    have hτγ_star_le : τ (γ s_star) ≤ C_τ * T_max * δ := by
      have h1 := (abs_le.mp (hτ_diff_bd s_star hs_star_mem)).1
      rw [hs_star_zero] at h1
      linarith
    have hγ_chord_le : ‖γ s_star - γ a‖ ≤ M_lip * C_τ * T_max * δ := by
      by_cases has_lt : a < s_star
      · have hint_σ : IntervalIntegrable σ_fn volume a s_star :=
          (hσ_cont.mono (uIcc_subset_Icc ha_Icc
            ⟨le_trans ha_Icc.1 hs_star_mem.1, hs_star_mem.2⟩)).intervalIntegrable
        have hint_γ' : IntervalIntegrable (derivWithin γ (Icc (0 : ℝ) 1)) volume a s_star := by
          have hγ'_cont : ContinuousOn (derivWithin γ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
            ((contDiffOn_succ_iff_derivWithin hud01).mp
              (show ContDiffOn ℝ ((0 : ℕ) + 1) γ (Icc (0 : ℝ) 1) from hγ_cd)).2.2.continuousOn
          exact (hγ'_cont.mono (uIcc_subset_Icc ha_Icc
            ⟨le_trans ha_Icc.1 hs_star_mem.1, hs_star_mem.2⟩)).intervalIntegrable
        have hftc_γ : ∫ r in a..s_star, derivWithin γ (Icc 0 1) r = γ s_star - γ a := by
          refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
            (hγ_cd.continuousOn.mono (uIcc_subset_Icc ha_Icc
              ⟨le_trans ha_Icc.1 hs_star_mem.1, hs_star_mem.2⟩))
            (fun r hr => ?_) hint_γ'
          rw [min_eq_left (le_of_lt has_lt), max_eq_right (le_of_lt has_lt)] at hr
          have hr01 : r ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt ha_Icc.1 hr.1, lt_of_lt_of_le hr.2 hs_star_mem.2⟩
          exact (((hγ_deriv_vec r (Ioo_subset_Icc_self hr01)).1).hasDerivAt
            (Icc_mem_nhds hr01.1 hr01.2)).hasDerivWithinAt
        have hftc_τ : ∫ r in a..s_star, σ_fn r = τ (γ s_star) - τ (γ a) := by
          refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
            ((hτ_cd.continuousOn.comp hγ_cd.continuousOn hγ_U).mono (uIcc_subset_Icc ha_Icc
              ⟨le_trans ha_Icc.1 hs_star_mem.1, hs_star_mem.2⟩))
            (fun r hr => ?_) hint_σ
          rw [min_eq_left (le_of_lt has_lt), max_eq_right (le_of_lt has_lt)] at hr
          have hr01 : r ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt ha_Icc.1 hr.1, lt_of_lt_of_le hr.2 hs_star_mem.2⟩
          exact (((hτγ_deriv r (Ioo_subset_Icc_self hr01)).hasDerivAt
            (Icc_mem_nhds hr01.1 hr01.2)).hasDerivWithinAt)
        have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (le_of_lt has_lt)
          (g := fun r => M_lip * σ_fn r)
          (Eventually.of_forall fun r hr => hγ'_norm_le r ⟨le_of_lt hr.1, le_trans hr.2 hs_star_mem.2⟩)
          (hint_σ.const_mul M_lip)
        rw [hftc_γ, intervalIntegral.integral_const_mul, hftc_τ] at hnorm_int
        calc ‖γ s_star - γ a‖ ≤ M_lip * (τ (γ s_star) - τ (γ a)) := hnorm_int
          _ ≤ M_lip * (C_τ * T_max * δ) :=
              mul_le_mul_of_nonneg_left (by linarith [hτa_nn, hτγ_star_le])
                (le_trans zero_le_one hM_lip_ge1)
          _ = M_lip * C_τ * T_max * δ := by ring
      · have hse : s_star = a := le_antisymm (le_of_not_gt has_lt) hs_star_mem.1
        rw [hse, sub_self, norm_zero]
        positivity
    have htot_dist : dist (γ a) (η s_star) ≤ r_margin / 4 := by
      rw [dist_comm, dist_eq_norm]
      calc ‖η s_star - γ a‖ ≤ ‖η s_star - γ s_star‖ + ‖γ s_star - γ a‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ * M_V + M_lip * C_τ * T_max * δ :=
            add_le_add (hη_dist_δ s_star hs_star_mem) hγ_chord_le
        _ ≤ r_margin / 4 := by
            have h_id : δ * (M_V + M_lip * C_τ * T_max + 1) - (δ * M_V + M_lip * C_τ * T_max * δ) =
                δ := by ring
            linarith only [hδ_pos, hδ_margin, h_id]
    have hd_a_le : d_fn a ≤ r_margin / 4 := by
      calc d_fn a ≤ Metric.infDist (η s_star) K_star + dist (γ a) (η s_star) :=
            Metric.infDist_le_infDist_add_dist
        _ = 0 + dist (γ a) (η s_star) := by rw [Metric.infDist_zero_of_mem hη_star_in_K]
        _ ≤ r_margin / 4 := by linarith only [htot_dist]
    linarith only [hd_a_eq, hd_a_le, hr_margin_pos]
  · -- Case `0 < τ (η a)`: concatenate `V_norm` trajectory from `SigmaSlice` to `η a` with `η`
    have hτηa_pos : 0 < τ (η a) := lt_of_not_ge hτηa
    let q₀ : SpacetimePt4 := η a
    have hq₀_U : q₀ ∈ U := hK_fat2_U (hη_in_fat2 a ⟨le_rfl, le_of_lt ha_lt1⟩)
    obtain ⟨hneg_dom, hhit_slice, _⟩ :=
      mem_odeMaxDomain_neg_tau_and_hit_slice hU hg4 hlor hτ_cd htimelike hzero_set hcauchy hq₀_U
    obtain ⟨_, h0_dom, hconv_dom, hc0, hc_d, _⟩ := odeMaxTraj4_props hU hV_cd1 hq₀_U
    let c₀ := odeMaxTraj4 V_norm U q₀
    let T₀ : ℝ := τ q₀
    have hT₀_pos : 0 < T₀ := hτηa_pos
    have hIcc_c₀ : Icc (- T₀) 0 ⊆ odeMaxDomain4 V_norm U q₀ :=
      hconv_dom.ordConnected.out hneg_dom h0_dom
    let γ₁ : ℝ → SpacetimePt4 := fun u => c₀ (- T₀ * (1 - u))
    let γ₂ : ℝ → SpacetimePt4 := fun u => η (a + (1 - a) * u)
    have hmap₁ : MapsTo (fun u : ℝ => - T₀ * (1 - u)) (Icc (0 : ℝ) 1) (Icc (- T₀) 0) :=
      fun u hu =>
        ⟨by
          have h1 := mul_le_mul_of_nonneg_left (show 1 - u ≤ 1 by linarith only [hu.1]) (le_of_lt hT₀_pos)
          linarith only [h1],
         by
          have h2 := mul_nonneg (le_of_lt hT₀_pos) (show 0 ≤ 1 - u by linarith only [hu.2])
          linarith only [h2]⟩
    have hmap₂ : MapsTo (fun u : ℝ => a + (1 - a) * u) (Icc (0 : ℝ) 1) (Icc a 1) :=
      fun u hu =>
        ⟨by
          have h1 := mul_nonneg (le_of_lt h1ma_pos) hu.1
          linarith only [h1],
         by
          have h2 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt h1ma_pos)
          linarith only [h2]⟩
    have hlin₁_cd : ContDiff ℝ 1 (fun u : ℝ => - T₀ * (1 - u)) :=
      contDiff_const.mul (contDiff_const.sub contDiff_id)
    have hlin₂_cd : ContDiff ℝ 1 (fun u : ℝ => a + (1 - a) * u) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hγ₁_cd : ContDiffOn ℝ 1 γ₁ (Icc 0 1) :=
      (((contDiffOn_two_odeMaxTraj4 hU hV_cd2 hq₀_U).of_le (by decide)).mono hIcc_c₀).comp
        hlin₁_cd.contDiffOn hmap₁
    have hγ₂_cd : ContDiffOn ℝ 1 γ₂ (Icc 0 1) :=
      hη_cd1.comp hlin₂_cd.contDiffOn hmap₂
    have hγ₁_deriv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
        derivWithin (fun r => γ₁ r α) (Icc 0 1) u =
          T₀ * V_norm (γ₁ u) α := by
      intro u hu α
      have h1 : HasDerivAt (fun r : ℝ => - T₀ * (1 - r)) T₀ u :=
        (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).const_mul (- T₀)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun z => c₀ z α) (V_norm (γ₁ u) α) (- T₀ * (1 - u)) :=
        (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _
          (hc_d (- T₀ * (1 - u)) (hIcc_c₀ (hmap₁ hu))).2
      exact ((h2.comp u h1).congr_deriv (mul_comm _ _)).hasDerivWithinAt.derivWithin (hud01 u hu)
    have hγ₂_deriv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
        derivWithin (fun r => γ₂ r α) (Icc 0 1) u =
          (1 - a) * derivWithin (fun z => η z α) (Icc a 1) (a + (1 - a) * u) := by
      intro u hu α
      have h1 : HasDerivWithinAt (fun r : ℝ => a + (1 - a) * r) (1 - a) (Icc 0 1) u :=
        ((hasDerivWithinAt_const u (Icc 0 1) a).fun_add
          ((hasDerivWithinAt_id u (Icc 0 1)).const_mul (1 - a))).congr_deriv (by ring)
      have hηc : ContDiffOn ℝ 1 (fun z => η z α) (Icc a 1) :=
        ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hη_cd1
      have h2 : HasDerivWithinAt (fun z => η z α)
          (derivWithin (fun z => η z α) (Icc a 1) (a + (1 - a) * u)) (Icc a 1) (a + (1 - a) * u) :=
        (hηc.differentiableOn one_ne_zero _ (hmap₂ hu)).hasDerivWithinAt
      exact ((h2.comp u h1 hmap₂).congr_deriv (mul_comm _ _)).derivWithin (hud01 u hu)
    obtain ⟨hΓ0, hΓ_half, hΓ1, hΓ_cd, hΓ_U, hΓ_fut, hΓ_wide⟩ :=
      smoothConcatCurves4_props (g4 := g4) (U := U) (τ := τ) (q₀ := q₀) (ε := 0)
        hγ₁_cd hγ₂_cd
        (fun u hu => (hc_d _ (hIcc_c₀ (hmap₁ hu))).1)
        (fun u hu => hK_fat2_U (hη_in_fat2 _ (hmap₂ hu)))
        (by dsimp [γ₁]; simp; exact hc0)
        (by dsimp [γ₂, q₀]; simp)
        (fun u hu => by
          simp_rw [hγ₁_deriv u hu]
          have h1 : (∑ α : Fin 4, pderivE4 α τ (γ₁ u) * (T₀ * V_norm (γ₁ u) α)) =
              T₀ * (∑ α : Fin 4, pderivE4 α τ (γ₁ u) * V_norm (γ₁ u) α) := by
            simp only [Fin.sum_univ_four]; ring
          rw [h1, hV_dτ (γ₁ u) (hc_d _ (hIcc_c₀ (hmap₁ hu))).1, mul_one]
          exact le_of_lt hT₀_pos)
        (fun u hu => by
          simp_rw [hγ₂_deriv u hu]
          have h1 :
              (∑ α : Fin 4, pderivE4 α τ (γ₂ u) *
                ((1 - a) * derivWithin (fun z => η z α) (Icc a 1) (a + (1 - a) * u))) =
              (1 - a) * (∑ α : Fin 4, pderivE4 α τ (η (a + (1 - a) * u)) *
                derivWithin (fun z => η z α) (Icc a 1) (a + (1 - a) * u)) := by
            dsimp [γ₂]; simp only [Fin.sum_univ_four]; ring
          rw [h1]
          exact mul_nonneg (le_of_lt h1ma_pos) (hη_fut_a1 _ (hmap₂ hu)))
        (fun u hu => by
          simp only [sq, zero_mul]
          simp_rw [hγ₁_deriv u hu]
          have h1 :
              dotProduct (fun α => T₀ * V_norm (γ₁ u) α)
                ((g4 (γ₁ u)).mulVec (fun α => T₀ * V_norm (γ₁ u) α)) =
              T₀ ^ 2 * dotProduct (fun α => V_norm (γ₁ u) α)
                ((g4 (γ₁ u)).mulVec (fun α => V_norm (γ₁ u) α)) := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
          rw [h1, hV_norm (γ₁ u) (hc_d _ (hIcc_c₀ (hmap₁ hu))).1]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
        (fun u hu => by
          simp only [sq, zero_mul]
          simp_rw [hγ₂_deriv u hu]
          have h1 :
              dotProduct (fun α => (1 - a) * derivWithin (fun z => η z α) (Icc a 1) (a + (1 - a) * u))
                ((g4 (γ₂ u)).mulVec
                  (fun α => (1 - a) * derivWithin (fun z => η z α) (Icc a 1) (a + (1 - a) * u))) =
              (1 - a) ^ 2 *
                dotProduct (fun α => derivWithin (fun z => η z α) (Icc a 1) (a + (1 - a) * u))
                  ((g4 (η (a + (1 - a) * u))).mulVec
                    (fun α => derivWithin (fun z => η z α) (Icc a 1) (a + (1 - a) * u))) := by
            dsimp [γ₂]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
          rw [h1]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hη_causal_a1 _ (hmap₂ hu)))
    have hΓ0_slice : smoothConcatCurves4 γ₁ γ₂ q₀ 0 ∈ SigmaSlice := by
      rw [hΓ0]; dsimp [γ₁]; simpa [T₀] using hhit_slice
    have hΓ1_star : smoothConcatCurves4 γ₁ γ₂ q₀ 1 = p_star := by
      rw [hΓ1]; dsimp [γ₂]
      rw [show a + (1 - a) * 1 = 1 by ring, hη1]
    have hq₀_in_K : q₀ ∈ K_star := by
      have hm := hK_star_prop (smoothConcatCurves4 γ₁ γ₂ q₀) 0 1 zero_le_one hΓ_cd hΓ_U
        (Or.inl ⟨hΓ0_slice, hΓ1_star⟩) hΓ_fut
        (fun u hu => by simpa using hΓ_wide u hu) (1 / 2) ⟨by norm_num, by norm_num⟩
      rwa [hΓ_half] at hm
    have hd_a_le : d_fn a ≤ r_margin / 4 := by
      calc d_fn a ≤ Metric.infDist q₀ K_star + dist (γ a) q₀ :=
            Metric.infDist_le_infDist_add_dist
        _ = 0 + ‖η a - γ a‖ := by
            rw [Metric.infDist_zero_of_mem hq₀_in_K, dist_comm, dist_eq_norm]
        _ ≤ δ * M_V := by rw [zero_add]; exact hη_dist_δ a ⟨le_rfl, le_of_lt ha_lt1⟩
        _ ≤ r_margin / 4 := by
            have : 0 ≤ δ * (M_lip * C_τ * T_max + 1) := by positivity
            linarith
    linarith [hd_a_eq, hr_margin_pos]



def capMatrix4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p₀ : SpacetimePt4) (c_0 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β =>
    g4 p₀ α β +
      ((1 + c_0 / (1 + c_0)) / (timeGradNorm4 g4 τ p₀) ^ 2) *
        pderivE4 α τ p₀ * pderivE4 β τ p₀

def capMatrixInv4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p₀ : SpacetimePt4) (c_0 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β =>
    (g4 p₀)⁻¹ α β + (2 + 1 / c_0) * observerU4 g4 τ p₀ α * observerU4 g4 τ p₀ β

def capSlope4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p₀ : SpacetimePt4) (c_0 : ℝ) : ℝ :=
  timeGradNorm4 g4 τ p₀ / (1 + 3 * Real.sqrt c_0)

def capHeight4 (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ) (p₀ : SpacetimePt4) (c_0 η : ℝ)
    (q : SpacetimePt4) : ℝ :=
  let α_s := capSlope4 g4 τ p₀ c_0
  let M_0 := capMatrix4 g4 τ p₀ c_0
  2 * α_s * η - (τ q - τ p₀) -
    α_s * Real.sqrt (η ^ 2 +
      dotProduct (fun α => (q - p₀) α) (M_0.mulVec (fun α => (q - p₀) α)))

lemma capMatrix4_props
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {p₀ : SpacetimePt4} (hp₀ : p₀ ∈ U)
    {c_0 : ℝ} (hc_0_pos : 0 < c_0) :
    let M_0 := capMatrix4 g4 τ p₀ c_0
    let M_0_inv := capMatrixInv4 g4 τ p₀ c_0
    M_0.IsSymm ∧
    M_0.PosDef ∧
    M_0 * M_0_inv = 1 ∧
    (∃ c_M > 0, ∀ v : SpacetimePt4,
      c_M * ‖v‖ ^ 2 ≤ dotProduct (fun α => v α) (M_0.mulVec (fun α => v α))) ∧
    (∀ w_dir : Fin 4 → ℝ,
      dotProduct w_dir (M_0_inv.mulVec w_dir) =
        dotProduct w_dir ((observerHInv4 g4 τ p₀).mulVec w_dir) +
          (1 / c_0) * (∑ α : Fin 4, observerU4 g4 τ p₀ α * w_dir α) ^ 2) := by
  intro M_0 M_0_inv
  have hgsym : ∀ α β : Fin 4, g4 p₀ α β = g4 p₀ β α :=
    fun α β => congrFun (congrFun (hlor.symm p₀ hp₀).eq β) α
  have hM_symm : M_0.IsSymm := by
    ext α β
    dsimp [M_0, capMatrix4]
    rw [hgsym β α]; ring
  obtain ⟨hκ_pos, hudτ, hgu, _, _⟩ := observerU4_identities hlor htimelike hp₀
  obtain ⟨_, hV_dτ, hV_g, hV_norm, _⟩ := normalizedTimeVec4_props hU hg4 hlor hτ_cd htimelike
  have hH_pd := (observerH_posDef hlor htimelike hp₀).1
  have hκ_ne : timeGradNorm4 g4 τ p₀ ≠ 0 := ne_of_gt hκ_pos
  have hc1_pos : 0 < 1 + c_0 := by linarith
  have hc1_ne : 1 + c_0 ≠ 0 := ne_of_gt hc1_pos
  have hc0_ne : c_0 ≠ 0 := ne_of_gt hc_0_pos
  have hM_pd : M_0.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM_symm.eq,
      fun v hv_ne => ?_⟩
    let V₀ := normalizedTimeVec4 g4 τ p₀
    let s : ℝ := ∑ α : Fin 4, pderivE4 α τ p₀ * v α
    let w : Fin 4 → ℝ := fun α => v α - s * V₀ α
    have hdw : ∑ α : Fin 4, pderivE4 α τ p₀ * w α = 0 := by
      have h1 : (∑ α : Fin 4, pderivE4 α τ p₀ * (v α - s * V₀ α)) =
          s - s * (∑ α : Fin 4, pderivE4 α τ p₀ * V₀ α) := by
        simp only [s, Fin.sum_univ_four]; ring
      change (∑ α : Fin 4, pderivE4 α τ p₀ * (v α - s * V₀ α)) = 0
      rw [h1, hV_dτ p₀ hp₀, mul_one, sub_self]
    have hgwV : ∑ α : Fin 4, w α * (∑ β : Fin 4, g4 p₀ α β * V₀ β) = 0 := by
      dsimp only [V₀]; simp_rw [hV_g p₀ hp₀]
      have h1 : (∑ α : Fin 4, w α * (- pderivE4 α τ p₀ / (timeGradNorm4 g4 τ p₀) ^ 2)) =
          - (1 / (timeGradNorm4 g4 τ p₀) ^ 2) * (∑ α : Fin 4, pderivE4 α τ p₀ * w α) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1, hdw, mul_zero]
    have hv_eq : v = fun α => s * V₀ α + w α := by ext α; dsimp only [w]; ring
    have hquad_split :
        dotProduct (star v) (M_0.mulVec v) =
        ((c_0 / (1 + c_0)) / (timeGradNorm4 g4 τ p₀) ^ 2) * s ^ 2 +
        dotProduct (star w) ((observerHCov4 g4 τ p₀).mulVec w) := by
      have h1 :
          dotProduct (star v) (M_0.mulVec v) =
          dotProduct v ((g4 p₀).mulVec v) +
          ((1 + c_0 / (1 + c_0)) / (timeGradNorm4 g4 τ p₀) ^ 2) * s ^ 2 := by
        dsimp only [M_0, capMatrix4, s]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      have h2 :
          dotProduct v ((g4 p₀).mulVec v) =
          s ^ 2 * dotProduct (fun α => V₀ α) ((g4 p₀).mulVec (fun α => V₀ α)) +
          2 * s * (∑ α : Fin 4, w α * (∑ β : Fin 4, g4 p₀ α β * V₀ β)) +
          dotProduct w ((g4 p₀).mulVec w) := by
        conv_lhs => rw [hv_eq]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
          hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
        ring
      have h3 :
          dotProduct (star w) ((observerHCov4 g4 τ p₀).mulVec w) =
          dotProduct w ((g4 p₀).mulVec w) +
          (2 / (timeGradNorm4 g4 τ p₀) ^ 2) * (∑ α : Fin 4, pderivE4 α τ p₀ * w α) ^ 2 := by
        dsimp only [observerHCov4]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [h1, h2, hV_norm p₀ hp₀, hgwV, h3, hdw]
      field_simp [hc1_ne, hκ_ne]
      ring
    rw [hquad_split]
    by_cases hw0 : w = 0
    · have hs_ne : s ≠ 0 := by
        intro hs0
        apply hv_ne
        rw [hv_eq, hs0, hw0]
        ext α; simp
      have hpos1 : 0 < ((c_0 / (1 + c_0)) / (timeGradNorm4 g4 τ p₀) ^ 2) * s ^ 2 :=
        mul_pos (div_pos (div_pos hc_0_pos hc1_pos) (sq_pos_of_pos hκ_pos)) (sq_pos_of_ne_zero hs_ne)
      have hw_zero : dotProduct (star w) ((observerHCov4 g4 τ p₀).mulVec w) = 0 := by
        simp [hw0]
      linarith
    · have hpos2 : 0 < dotProduct (star w) ((observerHCov4 g4 τ p₀).mulVec w) :=
        hH_pd.dotProduct_mulVec_pos hw0
      have hnn1 : 0 ≤ ((c_0 / (1 + c_0)) / (timeGradNorm4 g4 τ p₀) ^ 2) * s ^ 2 :=
        mul_nonneg (div_nonneg (div_nonneg (le_of_lt hc_0_pos) (le_of_lt hc1_pos)) (sq_nonneg _))
          (sq_nonneg _)
      linarith
  have hginv_symm : ∀ α β : Fin 4, (g4 p₀)⁻¹ α β = (g4 p₀)⁻¹ β α := by
    intro α β
    have hinv_sym : (g4 p₀)⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hlor.symm p₀ hp₀).eq]
    exact congrFun (congrFun hinv_sym.eq β) α
  have hdτ_ginv : ∀ γ : Fin 4,
      ∑ β : Fin 4, pderivE4 β τ p₀ * (g4 p₀)⁻¹ β γ =
        - timeGradNorm4 g4 τ p₀ * observerU4 g4 τ p₀ γ := by
    intro γ
    unfold observerU4 timeGradVec4
    have h1 : ∑ β : Fin 4, pderivE4 β τ p₀ * (g4 p₀)⁻¹ β γ =
        ∑ β : Fin 4, (g4 p₀)⁻¹ γ β * pderivE4 β τ p₀ :=
      Finset.sum_congr rfl fun β _ => by rw [hginv_symm β γ, mul_comm]
    rw [h1]
    field_simp [hκ_ne]
  have hmul_id : M_0 * M_0_inv = 1 := by
    have hgg := (g4_mul_inv_of_lorentzian hlor hp₀).1
    ext α γ
    rw [Matrix.mul_apply]
    dsimp [M_0, M_0_inv, capMatrix4, capMatrixInv4]
    have hsplit :
        (∑ β : Fin 4,
          (g4 p₀ α β + ((1 + c_0 / (1 + c_0)) / (timeGradNorm4 g4 τ p₀) ^ 2) *
            pderivE4 α τ p₀ * pderivE4 β τ p₀) *
          ((g4 p₀)⁻¹ β γ + (2 + 1 / c_0) * observerU4 g4 τ p₀ β * observerU4 g4 τ p₀ γ)) =
        (∑ β : Fin 4, g4 p₀ α β * (g4 p₀)⁻¹ β γ) +
        (2 + 1 / c_0) * observerU4 g4 τ p₀ γ * (∑ β : Fin 4, g4 p₀ α β * observerU4 g4 τ p₀ β) +
        ((1 + c_0 / (1 + c_0)) / (timeGradNorm4 g4 τ p₀) ^ 2) * pderivE4 α τ p₀ *
          (∑ β : Fin 4, pderivE4 β τ p₀ * (g4 p₀)⁻¹ β γ) +
        ((1 + c_0 / (1 + c_0)) / (timeGradNorm4 g4 τ p₀) ^ 2) * (2 + 1 / c_0) *
          pderivE4 α τ p₀ * observerU4 g4 τ p₀ γ *
          (∑ β : Fin 4, observerU4 g4 τ p₀ β * pderivE4 β τ p₀) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit]
    have hdelta : (∑ β : Fin 4, g4 p₀ α β * (g4 p₀)⁻¹ β γ) = (1 : Matrix (Fin 4) (Fin 4) ℝ) α γ := by
      rw [← Matrix.mul_apply, hgg]
    rw [hdelta, hgu α, hdτ_ginv γ, hudτ]
    field_simp [hκ_ne, hc1_ne, hc0_ne]
    ring
  let Sph : Set SpacetimePt4 := Metric.sphere (0 : SpacetimePt4) 1
  have hSph_cpt : IsCompact Sph := isCompact_sphere (0 : SpacetimePt4) 1
  have hSph_ne : Sph.Nonempty := ⟨basisE4 0, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [basisE4, EuclideanSpace.single]⟩
  let Q_M : SpacetimePt4 → ℝ := fun v =>
    dotProduct (fun α => v α) (M_0.mulVec (fun α => v α))
  have hQ_cont : Continuous Q_M := by
    dsimp [Q_M, dotProduct, Matrix.mulVec]
    refine continuous_finsetSum Finset.univ fun α _ => ?_
    exact ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous).mul
      (continuous_finsetSum Finset.univ fun β _ =>
        continuous_const.mul ((EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).continuous))
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hSph_cpt.exists_isMinOn hSph_ne hQ_cont.continuousOn
  let c_M : ℝ := Q_M w₀
  have hc_M_pos : 0 < c_M := by
    have hw_ne : (fun α : Fin 4 => w₀ α) ≠ 0 := by
      intro h0
      have hn1 : ‖w₀‖ = 1 := by simpa [Sph] using hw₀_mem
      have hw0 : w₀ = 0 := by ext i; exact congrFun h0 i
      linarith [norm_eq_zero.mpr hw0]
    have hpos := hM_pd.dotProduct_mulVec_pos hw_ne
    have heq : dotProduct (star fun α => w₀ α) (M_0.mulVec (fun α => w₀ α)) = c_M := by
      dsimp [c_M, Q_M]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    rwa [heq] at hpos
  have hcoerc : ∀ v : SpacetimePt4, c_M * ‖v‖ ^ 2 ≤ Q_M v := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0; simp [Q_M]
    · have hv_ne : ‖v‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hv0)
      let w : SpacetimePt4 := (1 / ‖v‖) • v
      have hw_sph : w ∈ Sph := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖v‖), one_div_mul_cancel hv_ne]
      have hle : c_M ≤ Q_M w := hw₀_min hw_sph
      have hscale : Q_M v = ‖v‖ ^ 2 * Q_M w := by
        dsimp [Q_M, w, dotProduct, Matrix.mulVec]
        simp only [Fin.sum_univ_four]
        field_simp [hv_ne]
      rw [hscale, mul_comm (‖v‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  refine ⟨hM_symm, hM_pd, hmul_id, ⟨c_M, hc_M_pos, hcoerc⟩, fun w_dir => ?_⟩
  dsimp [M_0_inv, capMatrixInv4, observerHInv4, dotProduct, Matrix.mulVec]
  simp only [Fin.sum_univ_four]
  ring

lemma capHeight4_contDiffOn_and_pderiv
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    {p₀ : SpacetimePt4} {c_0 : ℝ}
    (hM_symm : (capMatrix4 g4 τ p₀ c_0).IsSymm)
    {c_M : ℝ} (hc_M_pos : 0 < c_M)
    (hcoerc : ∀ v : SpacetimePt4,
      c_M * ‖v‖ ^ 2 ≤
        dotProduct (fun α => v α) ((capMatrix4 g4 τ p₀ c_0).mulVec (fun α => v α)))
    {η : ℝ} (hη_pos : 0 < η) :
    let M_0 := capMatrix4 g4 τ p₀ c_0
    let α_s := capSlope4 g4 τ p₀ c_0
    let Q_cap : SpacetimePt4 → ℝ := fun q =>
      dotProduct (fun α => (q - p₀) α) (M_0.mulVec (fun α => (q - p₀) α))
    let R_η : SpacetimePt4 → ℝ := fun q => Real.sqrt (η ^ 2 + Q_cap q)
    (∀ q : SpacetimePt4, 0 ≤ Q_cap q) ∧
    (∀ q : SpacetimePt4, 0 < R_η q) ∧
    ContDiffOn ℝ 1 (capHeight4 g4 τ p₀ c_0 η) U ∧
    capHeight4 g4 τ p₀ c_0 η p₀ = α_s * η ∧
    (∀ q ∈ U, ∀ γ : Fin 4,
      - pderivE4 γ (capHeight4 g4 τ p₀ c_0 η) q =
        pderivE4 γ τ q + α_s * ((M_0.mulVec (fun β => (q - p₀) β)) γ / R_η q)) := by
  intro M_0 α_s Q_cap_out R_η_out
  -- Quadratic form `Q_cap` and its derivatives
  let Q_cap : SpacetimePt4 → ℝ := fun q =>
    dotProduct (fun α => (q - p₀) α) (M_0.mulVec (fun α => (q - p₀) α))
  have hQ_nn : ∀ q : SpacetimePt4, 0 ≤ Q_cap q :=
    fun q => le_trans (by positivity) (hcoerc (q - p₀))
  have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q_cap := by
    dsimp [Q_cap, dotProduct, Matrix.mulVec]
    refine ContDiff.sum fun α _ => ?_
    exact (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.sub contDiff_const))).mul
      (ContDiff.sum fun β _ =>
        contDiff_const.mul (((EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).contDiff.comp
          (contDiff_id.sub contDiff_const))))
  have hpderiv_Q : ∀ (q : SpacetimePt4) (γ : Fin 4),
      pderivE4 γ Q_cap q = 2 * (M_0.mulVec (fun β => (q - p₀) β)) γ := by
    intro q γ
    have hM_sym_fn : ∀ α β : Fin 4, M_0 α β = M_0 β α :=
      fun α β => congrFun (congrFun hM_symm.eq β) α
    have hfd_c : ∀ α : Fin 4,
        HasFDerivAt (fun z : SpacetimePt4 => (z - p₀) α) (EuclideanSpace.proj α) q :=
      fun α => (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt).sub
        (hasFDerivAt_const ((p₀ : SpacetimePt4) α) q)).congr_fderiv (sub_zero _)
    have hfd_Q : HasFDerivAt Q_cap
        (∑ α : Fin 4,
          (((q - p₀) α) • (∑ β : Fin 4, (M_0 α β) • (EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ)) +
          (∑ β : Fin 4, M_0 α β * (q - p₀) β) • (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ))) q := by
      dsimp only [Q_cap, dotProduct, Matrix.mulVec]
      exact HasFDerivAt.fun_sum fun α _ =>
        (hfd_c α).mul (HasFDerivAt.fun_sum fun β _ => (hfd_c β).const_mul (M_0 α β))
    change fderiv ℝ Q_cap q (basisE4 γ) = _
    rw [hfd_Q.fderiv]
    dsimp [Matrix.mulVec, dotProduct]
    fin_cases γ <;>
      simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four,
        hM_sym_fn 1 0, hM_sym_fn 2 0, hM_sym_fn 3 0,
        hM_sym_fn 2 1, hM_sym_fn 3 1, hM_sym_fn 3 2] <;>
      ring
  let R_η : SpacetimePt4 → ℝ := fun q => Real.sqrt (η ^ 2 + Q_cap q)
  have hR_pos : ∀ q : SpacetimePt4, 0 < R_η q :=
    fun q => Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη_pos) (hQ_nn q))
  have hR_cd : ContDiff ℝ 1 R_η := by
    rw [contDiff_iff_contDiffAt]
    intro q
    exact ((contDiff_const.add hQ_cd).contDiffAt.sqrt
      (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη_pos) (hQ_nn q)))).of_le (by simp)
  have hH_cd : ContDiffOn ℝ 1 (capHeight4 g4 τ p₀ c_0 η) U := by
    change ContDiffOn ℝ 1 (fun q => 2 * α_s * η - (τ q - τ p₀) - α_s * R_η q) U
    exact (contDiffOn_const.sub ((hτ_cd.of_le (by decide)).sub contDiffOn_const)).sub
      (contDiffOn_const.mul hR_cd.contDiffOn)
  have hH_p₀ : capHeight4 g4 τ p₀ c_0 η p₀ = α_s * η := by
    dsimp [capHeight4, capSlope4, α_s]
    simp [Real.sqrt_sq (le_of_lt hη_pos)]
    ring
  have hpderiv_R : ∀ (q : SpacetimePt4) (γ : Fin 4),
      pderivE4 γ R_η q = (M_0.mulVec (fun β => (q - p₀) β)) γ / R_η q := by
    intro q γ
    have hpos_arg : 0 < η ^ 2 + Q_cap q :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hη_pos) (hQ_nn q)
    have hfd_in : DifferentiableAt ℝ (fun z => η ^ 2 + Q_cap z) q :=
      (differentiableAt_const (η ^ 2)).add ((hQ_cd.of_le (by simp)).differentiable one_ne_zero q)
    have hfd : HasFDerivAt R_η
        (((1 / (2 * Real.sqrt (η ^ 2 + Q_cap q))) : ℝ) • fderiv ℝ (fun z => η ^ 2 + Q_cap z) q) q :=
      (Real.hasDerivAt_sqrt (ne_of_gt hpos_arg)).comp_hasFDerivAt q hfd_in.hasFDerivAt
    change fderiv ℝ R_η q (basisE4 γ) = _
    rw [hfd.fderiv, _root_.smul_apply, smul_eq_mul]
    have hfd_sum : fderiv ℝ (fun z => η ^ 2 + Q_cap z) q (basisE4 γ) = pderivE4 γ Q_cap q := by
      change pderivE4 γ (fun z => η ^ 2 + Q_cap z) q = _
      rw [pderivE4_add (differentiableAt_const _)
        ((hQ_cd.of_le (by simp)).differentiable one_ne_zero q)]
      have hc0 : pderivE4 γ (fun _ : SpacetimePt4 => η ^ 2) q = 0 := by
        dsimp [pderivE4]; simp
      rw [hc0, zero_add]
    rw [hfd_sum, hpderiv_Q q γ]
    change (1 / (2 * R_η q)) * (2 * (M_0.mulVec (fun β => (q - p₀) β)) γ) = _
    field_simp [ne_of_gt (hR_pos q)]
  have hpderiv_H : ∀ q ∈ U, ∀ γ : Fin 4,
      - pderivE4 γ (capHeight4 g4 τ p₀ c_0 η) q =
        pderivE4 γ τ q + α_s * ((M_0.mulVec (fun β => (q - p₀) β)) γ / R_η q) := by
    intro q hq γ
    have hdτ_q : DifferentiableAt ℝ τ q :=
      differentiableAt_of_contDiffOn hU (by decide) hτ_cd hq
    have hdR_q : DifferentiableAt ℝ R_η q := hR_cd.differentiable one_ne_zero q
    change - pderivE4 γ (fun z => (2 * α_s * η - (τ z - τ p₀)) - α_s * R_η z) q = _
    rw [pderivE4_sub (f := fun z => 2 * α_s * η - (τ z - τ p₀)) (g := fun z => α_s * R_η z)
      ((differentiableAt_const _).sub (hdτ_q.sub (differentiableAt_const _)))
      (hdR_q.const_mul α_s)]
    rw [pderivE4_sub (f := fun _ => 2 * α_s * η) (g := fun z => τ z - τ p₀)
      (differentiableAt_const _) (hdτ_q.sub (differentiableAt_const _))]
    rw [pderivE4_sub (f := τ) (g := fun _ => τ p₀) hdτ_q (differentiableAt_const _),
      pderivE4_const_mul α_s R_η q γ, hpderiv_R q γ]
    have hc1 : pderivE4 γ (fun _ : SpacetimePt4 => 2 * α_s * η) q = 0 := by dsimp [pderivE4]; simp
    have hc2 : pderivE4 γ (fun _ : SpacetimePt4 => τ p₀) q = 0 := by dsimp [pderivE4]; simp
    rw [hc1, hc2]
    ring
  exact ⟨hQ_nn, hR_pos, hH_cd, hH_p₀, hpderiv_H⟩

lemma exists_capHeight4_ball
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {p₀ : SpacetimePt4} (hp₀ : p₀ ∈ U)
    {c_0 : ℝ} (hc_0_pos : 0 < c_0) :
    ∃ (r_ball c_M : ℝ),
      0 < r_ball ∧ 0 < c_M ∧
      Metric.closedBall p₀ (2 * r_ball) ⊆ U ∧
      (∀ v : SpacetimePt4,
        c_M * ‖v‖ ^ 2 ≤
          dotProduct (fun α => v α) ((capMatrix4 g4 τ p₀ c_0).mulVec (fun α => v α))) ∧
      ∀ η : ℝ, 0 < η →
        ContDiffOn ℝ 1 (capHeight4 g4 τ p₀ c_0 η) U ∧
        capHeight4 g4 τ p₀ c_0 η p₀ = capSlope4 g4 τ p₀ c_0 * η ∧
        (∀ q ∈ Metric.closedBall p₀ (2 * r_ball),
          (∑ α : Fin 4, ∑ β : Fin 4,
            (g4 q)⁻¹ α β *
              pderivE4 α (capHeight4 g4 τ p₀ c_0 η) q *
              pderivE4 β (capHeight4 g4 τ p₀ c_0 η) q ≤ 0) ∧
          (0 ≤ ∑ α : Fin 4,
            observerU4 g4 τ q α * (- pderivE4 α (capHeight4 g4 τ p₀ c_0 η) q))) := by
  let M_0 := capMatrix4 g4 τ p₀ c_0
  let M_0_inv := capMatrixInv4 g4 τ p₀ c_0
  let α_s := capSlope4 g4 τ p₀ c_0
  let κ₀ := timeGradNorm4 g4 τ p₀
  let u₀ := observerU4 g4 τ p₀
  obtain ⟨hM_symm, _, hmul_id, ⟨c_M, hc_M_pos, hcoerc⟩, hMinv_split⟩ :=
    capMatrix4_props hU hg4 hlor hτ_cd htimelike hp₀ hc_0_pos
  obtain ⟨hκ_pos, hudτ, _, _, _⟩ := observerU4_identities hlor htimelike hp₀
  have hHinv_pd := (observerH_posDef hlor htimelike hp₀).2
  have hmul_comm : M_0_inv * M_0 = 1 := mul_eq_one_comm.mp hmul_id
  have hsqrt_c0_pos : 0 < Real.sqrt c_0 := Real.sqrt_pos.mpr hc_0_pos
  have hα_s_pos : 0 < α_s := div_pos hκ_pos (by positivity)
  have hκ_eq_α : κ₀ = α_s * (1 + 3 * Real.sqrt c_0) := by
    dsimp [α_s, capSlope4, κ₀]
    field_simp [ne_of_gt (show 0 < 1 + 3 * Real.sqrt c_0 by positivity)]
  -- Coercivity of `observerHInv4 g4 τ p₀` on `Fin 4 → ℝ` to bound `|w_dir α|` uniformly
  let Sph : Set SpacetimePt4 := Metric.sphere (0 : SpacetimePt4) 1
  have hSph_cpt : IsCompact Sph := isCompact_sphere (0 : SpacetimePt4) 1
  have hSph_ne : Sph.Nonempty := ⟨basisE4 0, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [basisE4, EuclideanSpace.single]⟩
  let Q_Hi : SpacetimePt4 → ℝ := fun v =>
    dotProduct (fun α => v α) ((observerHInv4 g4 τ p₀).mulVec (fun α => v α))
  have hQ_Hi_cont : Continuous Q_Hi := by
    dsimp [Q_Hi, dotProduct, Matrix.mulVec]
    refine continuous_finsetSum Finset.univ fun α _ => ?_
    exact ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous).mul
      (continuous_finsetSum Finset.univ fun β _ =>
        continuous_const.mul ((EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).continuous))
  obtain ⟨w₁, hw₁_mem, hw₁_min⟩ := hSph_cpt.exists_isMinOn hSph_ne hQ_Hi_cont.continuousOn
  let c_Hi : ℝ := Q_Hi w₁
  have hc_Hi_pos : 0 < c_Hi := by
    have hw_ne : (fun α : Fin 4 => w₁ α) ≠ 0 := by
      intro h0
      have hn1 : ‖w₁‖ = 1 := by simpa [Sph] using hw₁_mem
      have hw0 : w₁ = 0 := by ext i; exact congrFun h0 i
      linarith [norm_eq_zero.mpr hw0]
    have hpos := hHinv_pd.dotProduct_mulVec_pos hw_ne
    have heq : dotProduct (star fun α => w₁ α) ((observerHInv4 g4 τ p₀).mulVec (fun α => w₁ α)) = c_Hi := by
      dsimp [c_Hi, Q_Hi]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    rwa [heq] at hpos
  have hHi_coerc : ∀ w_dir : Fin 4 → ℝ,
      c_Hi * (∑ α : Fin 4, (w_dir α) ^ 2) ≤ dotProduct w_dir ((observerHInv4 g4 τ p₀).mulVec w_dir) := by
    intro w_dir
    let v : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm w_dir
    have hv_norm_sq : ‖v‖ ^ 2 = ∑ α : Fin 4, (w_dir α) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Real.norm_eq_abs, sq_abs]; rfl
    change c_Hi * (∑ α : Fin 4, (w_dir α) ^ 2) ≤ Q_Hi v
    rw [← hv_norm_sq]
    by_cases hv0 : v = 0
    · rw [hv0]; simp [Q_Hi]
    · have hv_ne : ‖v‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hv0)
      let w : SpacetimePt4 := (1 / ‖v‖) • v
      have hw_sph : w ∈ Sph := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖v‖), one_div_mul_cancel hv_ne]
      have hle : c_Hi ≤ Q_Hi w := hw₁_min hw_sph
      have hscale : Q_Hi v = ‖v‖ ^ 2 * Q_Hi w := by
        dsimp [Q_Hi, w, dotProduct, Matrix.mulVec]
        simp only [Fin.sum_univ_four]
        field_simp [hv_ne]
      rw [hscale, mul_comm (‖v‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  -- Uniform bound on `|V₀_η(q) α|` and continuity choice of `r_ball`
  let M_V0_bd : ℝ := (∑ α : Fin 4, |pderivE4 α τ p₀|) + α_s * (2 / Real.sqrt c_Hi) + 1
  have hM_V0_pos : 0 < M_V0_bd := by dsimp [M_V0_bd]; positivity
  let μ_neg : ℝ := (α_s ^ 2 * (4 * Real.sqrt c_0 + 3 * c_0)) / 2
  have hμ_neg_pos : 0 < μ_neg := by dsimp [μ_neg]; positivity
  let μ_pos : ℝ := (α_s * (1 + 2 * Real.sqrt c_0)) / 2
  have hμ_pos_pos : 0 < μ_pos := by dsimp [μ_pos]; positivity
  have hginv3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => (g4 p)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg4 fun p hp => ne_of_lt (hlor.det_neg p hp)
  have hdτ2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (pderivE4 α τ) U :=
    fun α => contDiffOn_pderivE4 hU (n := 2) hτ_cd α
  have hu_cont : ∀ α : Fin 4, ContinuousOn (fun q => observerU4 g4 τ q α) U := by
    intro α
    unfold observerU4 timeGradVec4 timeGradNorm4
    have hnum : ContinuousOn (fun q => - ∑ ν : Fin 4, (g4 q)⁻¹ α ν * pderivE4 ν τ q) U :=
      (continuousOn_finsetSum Finset.univ fun ν _ =>
        ((hginv3 α ν).continuousOn).mul ((hdτ2 ν).continuousOn)).neg
    have hden : ContinuousOn
        (fun q => Real.sqrt (- ∑ μ : Fin 4, ∑ ν : Fin 4, (g4 q)⁻¹ μ ν * pderivE4 μ τ q * pderivE4 ν τ q)) U :=
      (continuousOn_finsetSum Finset.univ fun μ _ =>
        continuousOn_finsetSum Finset.univ fun ν _ =>
          (((hginv3 μ ν).continuousOn).mul ((hdτ2 μ).continuousOn)).mul ((hdτ2 ν).continuousOn)).neg.sqrt
    exact hnum.div hden fun q hq =>
      ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr (htimelike q hq)))
  let G_max : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, |(g4 p₀)⁻¹ α β| + 1
  let U_max : ℝ := ∑ α : Fin 4, |u₀ α| + 1
  have hG_max_pos : 0 < G_max := by dsimp [G_max]; positivity
  have hU_max_pos : 0 < U_max := by dsimp [U_max]; positivity
  let E_pert : SpacetimePt4 → ℝ := fun q =>
    (∑ α : Fin 4, ∑ β : Fin 4, |(g4 q)⁻¹ α β - (g4 p₀)⁻¹ α β|) +
    (∑ α : Fin 4, |pderivE4 α τ q - pderivE4 α τ p₀|) +
    (∑ α : Fin 4, |observerU4 g4 τ q α - u₀ α|)
  have hE_cont : ContinuousOn E_pert U := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact continuousOn_finsetSum Finset.univ fun α _ =>
        continuousOn_finsetSum Finset.univ fun β _ =>
          (((hginv3 α β).continuousOn).sub continuousOn_const).abs
    · exact continuousOn_finsetSum Finset.univ fun α _ =>
        (((hdτ2 α).continuousOn).sub continuousOn_const).abs
    · exact continuousOn_finsetSum Finset.univ fun α _ =>
        ((hu_cont α).sub continuousOn_const).abs
  have hE_zero : E_pert p₀ = 0 := by dsimp [E_pert, u₀]; simp
  let ε_target : ℝ := min 1 (min
    (μ_neg / ((2 * M_V0_bd + 1) ^ 2 + 2 * G_max * (2 * M_V0_bd + 1) + 1))
    (μ_pos / (U_max + 2 * M_V0_bd + 1)))
  have hε_target_pos : 0 < ε_target :=
    lt_min zero_lt_one (lt_min (div_pos hμ_neg_pos (by positivity)) (div_pos hμ_pos_pos (by positivity)))
  obtain ⟨r_U, hr_U_pos, hr_U_sub⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  have hE_nhds : ∀ᶠ q in nhds p₀, E_pert q < ε_target := by
    have hcont_at : ContinuousAt E_pert p₀ := hE_cont.continuousAt (hU.mem_nhds hp₀)
    have hmem : Iio ε_target ∈ nhds (E_pert p₀) := by rw [hE_zero]; exact Iio_mem_nhds hε_target_pos
    exact hcont_at.eventually hmem
  obtain ⟨r_E, hr_E_pos, hr_E⟩ := Metric.eventually_nhds_iff.mp hE_nhds
  let r_ball : ℝ := min (r_U / 4) (r_E / 4)
  have hr_ball_pos : 0 < r_ball := lt_min (by positivity) (by positivity)
  have hball_U : Metric.closedBall p₀ (2 * r_ball) ⊆ U := by
    intro q hq
    apply hr_U_sub
    rw [Metric.mem_ball]
    have h1 : dist q p₀ ≤ 2 * r_ball := Metric.mem_closedBall.mp hq
    have h2 : r_ball ≤ r_U / 4 := min_le_left _ _
    linarith
  have hE_on_ball : ∀ q ∈ Metric.closedBall p₀ (2 * r_ball), E_pert q < ε_target := by
    intro q hq
    apply hr_E
    have h1 : dist q p₀ ≤ 2 * r_ball := Metric.mem_closedBall.mp hq
    have h2 : r_ball ≤ r_E / 4 := min_le_right _ _
    linarith
  refine ⟨r_ball, c_M, hr_ball_pos, hc_M_pos, hball_U, hcoerc, fun η hη_pos => ?_⟩
  let Q_cap : SpacetimePt4 → ℝ := fun q =>
    dotProduct (fun α => (q - p₀) α) (M_0.mulVec (fun α => (q - p₀) α))
  let R_η : SpacetimePt4 → ℝ := fun q => Real.sqrt (η ^ 2 + Q_cap q)
  obtain ⟨hQ_nn, hR_pos, hH_cd, hH_p₀, hpderiv_H⟩ :=
    capHeight4_contDiffOn_and_pderiv hU hτ_cd hM_symm hc_M_pos hcoerc hη_pos
  refine ⟨hH_cd, hH_p₀, fun q hq_ball => ?_⟩
  have hq_U : q ∈ U := hball_U hq_ball
  let w_dir : Fin 4 → ℝ := fun γ => (M_0.mulVec (fun β => (q - p₀) β)) γ / R_η q
  have hω_Minv : dotProduct w_dir (M_0_inv.mulVec w_dir) ≤ 1 := by
    have hR_ne : R_η q ≠ 0 := ne_of_gt (hR_pos q)
    have hR_sq : (R_η q) ^ 2 = η ^ 2 + Q_cap q :=
      Real.sq_sqrt (le_of_lt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη_pos) (hQ_nn q)))
    let x : Fin 4 → ℝ := fun β => (q - p₀) β
    have h1 : dotProduct w_dir (M_0_inv.mulVec w_dir) =
        dotProduct (M_0.mulVec x) (M_0_inv.mulVec (M_0.mulVec x)) / (R_η q) ^ 2 := by
      dsimp [w_dir, x, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_four]
      field_simp [hR_ne]
    have h2 : M_0_inv.mulVec (M_0.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, hmul_comm, Matrix.one_mulVec]
    have h3 : dotProduct (M_0.mulVec x) x = Q_cap q := by
      have hM_sym_fn : ∀ α β : Fin 4, M_0 α β = M_0 β α :=
        fun α β => congrFun (congrFun hM_symm.eq β) α
      dsimp [Q_cap, x, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_four, hM_sym_fn 1 0, hM_sym_fn 2 0, hM_sym_fn 3 0,
        hM_sym_fn 2 1, hM_sym_fn 3 1, hM_sym_fn 3 2]
      ring
    rw [h1, h2, h3, hR_sq]
    exact div_le_one_of_le₀ (by linarith [sq_pos_of_pos hη_pos]) (le_of_lt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη_pos) (hQ_nn q)))
  have hω_Hi_and_u :
      dotProduct w_dir ((observerHInv4 g4 τ p₀).mulVec w_dir) ≤ 1 ∧
      (∑ α : Fin 4, u₀ α * w_dir α) ^ 2 ≤ c_0 := by
    have hsp := hMinv_split w_dir
    rw [hsp] at hω_Minv
    have hHi_nn : 0 ≤ dotProduct w_dir ((observerHInv4 g4 τ p₀).mulVec w_dir) :=
      le_trans (mul_nonneg (le_of_lt hc_Hi_pos) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (hHi_coerc w_dir)
    have hu_nn : 0 ≤ (1 / c_0) * (∑ α : Fin 4, u₀ α * w_dir α) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    refine ⟨by linarith, ?_⟩
    have hle1 : (1 / c_0) * (∑ α : Fin 4, u₀ α * w_dir α) ^ 2 ≤ 1 := by linarith
    have hm := mul_le_mul_of_nonneg_left hle1 (le_of_lt hc_0_pos)
    rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hc_0_pos), one_mul, mul_one] at hm
  have huω_abs : |∑ α : Fin 4, u₀ α * w_dir α| ≤ Real.sqrt c_0 := by
    have hsq := Real.sqrt_le_sqrt hω_Hi_and_u.2
    rwa [Real.sqrt_sq_eq_abs] at hsq
  have hω_ginv_le1 : dotProduct w_dir ((g4 p₀)⁻¹.mulVec w_dir) ≤ 1 := by
    have hrel : dotProduct w_dir ((g4 p₀)⁻¹.mulVec w_dir) =
        dotProduct w_dir ((observerHInv4 g4 τ p₀).mulVec w_dir) -
        2 * (∑ α : Fin 4, u₀ α * w_dir α) ^ 2 := by
      dsimp [observerHInv4, u₀, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_four]; ring
    rw [hrel]
    linarith [hω_Hi_and_u.1, sq_nonneg (∑ α : Fin 4, u₀ α * w_dir α)]
  have hω_sum_abs : ∑ α : Fin 4, |w_dir α| ≤ 2 / Real.sqrt c_Hi := by
    have h1 : (∑ α : Fin 4, |w_dir α|) ^ 2 ≤ 4 * (∑ α : Fin 4, (w_dir α) ^ 2) := by
      have h_id : 4 * (∑ α : Fin 4, (w_dir α) ^ 2) - (∑ α : Fin 4, |w_dir α|) ^ 2 =
          (|w_dir 0| - |w_dir 1|) ^ 2 + (|w_dir 0| - |w_dir 2|) ^ 2 + (|w_dir 0| - |w_dir 3|) ^ 2 +
          (|w_dir 1| - |w_dir 2|) ^ 2 + (|w_dir 1| - |w_dir 3|) ^ 2 + (|w_dir 2| - |w_dir 3|) ^ 2 := by
        simp only [Fin.sum_univ_four]; rw [← sq_abs (w_dir 0), ← sq_abs (w_dir 1), ← sq_abs (w_dir 2), ← sq_abs (w_dir 3)]; ring
      have h_nn : 0 ≤ (|w_dir 0| - |w_dir 1|) ^ 2 + (|w_dir 0| - |w_dir 2|) ^ 2 + (|w_dir 0| - |w_dir 3|) ^ 2 +
          (|w_dir 1| - |w_dir 2|) ^ 2 + (|w_dir 1| - |w_dir 3|) ^ 2 + (|w_dir 2| - |w_dir 3|) ^ 2 := by positivity
      linarith
    have h2 : ∑ α : Fin 4, (w_dir α) ^ 2 ≤ 1 / c_Hi := by
      rw [le_div_iff₀ hc_Hi_pos, mul_comm]
      exact le_trans (hHi_coerc w_dir) hω_Hi_and_u.1
    have h3 : (∑ α : Fin 4, |w_dir α|) ^ 2 ≤ (2 / Real.sqrt c_Hi) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hc_Hi_pos)]
      calc (∑ α : Fin 4, |w_dir α|) ^ 2 ≤ 4 * (∑ α : Fin 4, (w_dir α) ^ 2) := h1
        _ ≤ 4 * (1 / c_Hi) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 2 ^ 2 / c_Hi := by ring
    have h4 := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      Real.sqrt_sq (by positivity)] at h4
  let V₀_vec : Fin 4 → ℝ := fun α => pderivE4 α τ p₀ + α_s * w_dir α
  let V_vec : Fin 4 → ℝ := fun α => pderivE4 α τ q + α_s * w_dir α
  have hV_eq_neg_dH : ∀ α : Fin 4, - pderivE4 α (capHeight4 g4 τ p₀ c_0 η) q = V_vec α :=
    fun α => hpderiv_H q hq_U α
  have hV0_sum_le : ∑ α : Fin 4, |V₀_vec α| ≤ M_V0_bd := by
    calc ∑ α : Fin 4, |pderivE4 α τ p₀ + α_s * w_dir α|
        ≤ ∑ α : Fin 4, (|pderivE4 α τ p₀| + α_s * |w_dir α|) := by
          refine Finset.sum_le_sum fun α _ => ?_
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_of_pos hα_s_pos]
      _ = (∑ α : Fin 4, |pderivE4 α τ p₀|) + α_s * (∑ α : Fin 4, |w_dir α|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ M_V0_bd := by
          dsimp [M_V0_bd]
          linarith [mul_le_mul_of_nonneg_left hω_sum_abs (le_of_lt hα_s_pos)]
  have hE_lt : E_pert q < ε_target := hE_on_ball q hq_ball
  have hε_le1 : ε_target ≤ 1 := min_le_left _ _
  have hdτ_diff_le : ∑ α : Fin 4, |V_vec α - V₀_vec α| ≤ E_pert q := by
    have h1 : ∀ α : Fin 4, V_vec α - V₀_vec α = pderivE4 α τ q - pderivE4 α τ p₀ :=
      fun α => by dsimp [V_vec, V₀_vec]; ring
    simp_rw [h1]
    dsimp [E_pert]
    have hnn1 : 0 ≤ ∑ α : Fin 4, ∑ β : Fin 4, |(g4 q)⁻¹ α β - (g4 p₀)⁻¹ α β| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn2 : 0 ≤ ∑ α : Fin 4, |observerU4 g4 τ q α - u₀ α| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hV_sum_le : ∑ α : Fin 4, |V_vec α| ≤ 2 * M_V0_bd + 1 := by
    have h1 : ∑ α : Fin 4, |V_vec α| ≤ (∑ α : Fin 4, |V₀_vec α|) + (∑ α : Fin 4, |V_vec α - V₀_vec α|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun α _ => ?_
      simpa using abs_add_le (V₀_vec α) (V_vec α - V₀_vec α)
    linarith
  -- Pointwise bounds at `p₀`
  have hginv_symm : ∀ α β : Fin 4, (g4 p₀)⁻¹ α β = (g4 p₀)⁻¹ β α := by
    intro α β
    have hinv_sym : (g4 p₀)⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hlor.symm p₀ hp₀).eq]
    exact congrFun (congrFun hinv_sym.eq β) α
  have hV0_quad_p₀ :
      (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * V₀_vec α * V₀_vec β) ≤ - 2 * μ_neg := by
    have hdτ_sq : (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * pderivE4 α τ p₀ * pderivE4 β τ p₀) =
        - κ₀ ^ 2 := by
      dsimp [κ₀, timeGradNorm4]
      have hpos : 0 < - ∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * pderivE4 α τ p₀ * pderivE4 β τ p₀ :=
        neg_pos.mpr (htimelike p₀ hp₀)
      rw [Real.sq_sqrt (le_of_lt hpos), neg_neg]
    have hcross : (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * pderivE4 α τ p₀ * w_dir β) =
        - κ₀ * (∑ β : Fin 4, u₀ β * w_dir β) := by
      unfold u₀ observerU4 timeGradVec4
      have hκ_ne : κ₀ ≠ 0 := ne_of_gt hκ_pos
      have h1 : (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * pderivE4 α τ p₀ * w_dir β) =
          ∑ β : Fin 4, (∑ α : Fin 4, (g4 p₀)⁻¹ β α * pderivE4 α τ p₀) * w_dir β := by
        simp only [Fin.sum_univ_four, hginv_symm 1 0, hginv_symm 2 0, hginv_symm 3 0,
          hginv_symm 2 1, hginv_symm 3 1, hginv_symm 3 2]; ring
      rw [h1]
      change _ = - κ₀ * (∑ β : Fin 4, ((- ∑ ν : Fin 4, (g4 p₀)⁻¹ β ν * pderivE4 ν τ p₀) / κ₀) * w_dir β)
      simp only [Fin.sum_univ_four]
      field_simp [hκ_ne]
      ring
    have hexp :
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * V₀_vec α * V₀_vec β) =
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * pderivE4 α τ p₀ * pderivE4 β τ p₀) +
        2 * α_s * (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * pderivE4 α τ p₀ * w_dir β) +
        α_s ^ 2 * dotProduct w_dir ((g4 p₀)⁻¹.mulVec w_dir) := by
      dsimp [V₀_vec, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_four, hginv_symm 1 0, hginv_symm 2 0, hginv_symm 3 0,
        hginv_symm 2 1, hginv_symm 3 1, hginv_symm 3 2]; ring
    rw [hexp, hdτ_sq, hcross]
    have hlow_u : - Real.sqrt c_0 ≤ ∑ β : Fin 4, u₀ β * w_dir β := (abs_le.mp huω_abs).1
    have h1 : 2 * α_s * (- κ₀ * (∑ β : Fin 4, u₀ β * w_dir β)) ≤ 2 * α_s * κ₀ * Real.sqrt c_0 := by
      have hm := mul_le_mul_of_nonneg_left (neg_le_neg hlow_u)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * α_s) (le_of_lt hκ_pos))
      linarith
    have h2 : α_s ^ 2 * dotProduct w_dir ((g4 p₀)⁻¹.mulVec w_dir) ≤ α_s ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hω_ginv_le1 (sq_nonneg _)
    have h_alg : - κ₀ ^ 2 + 2 * α_s * κ₀ * Real.sqrt c_0 + α_s ^ 2 * 1 = - 2 * μ_neg := by
      dsimp [μ_neg]
      rw [hκ_eq_α]
      have hsq_c0 : (Real.sqrt c_0) ^ 2 = c_0 := Real.sq_sqrt (le_of_lt hc_0_pos)
      linear_combination - 3 * α_s ^ 2 * hsq_c0
    linarith
  have hV0_u_p₀ : 2 * μ_pos ≤ ∑ α : Fin 4, u₀ α * V₀_vec α := by
    have h1 : (∑ α : Fin 4, u₀ α * V₀_vec α) =
        (∑ α : Fin 4, u₀ α * pderivE4 α τ p₀) + α_s * (∑ α : Fin 4, u₀ α * w_dir α) := by
      dsimp [V₀_vec]; simp only [Fin.sum_univ_four]; ring
    rw [h1, hudτ]
    have hlow_u : - Real.sqrt c_0 ≤ ∑ α : Fin 4, u₀ α * w_dir α := (abs_le.mp huω_abs).1
    have hm := mul_le_mul_of_nonneg_left hlow_u (le_of_lt hα_s_pos)
    change 2 * (α_s * (1 + 2 * Real.sqrt c_0) / 2) ≤ κ₀ + α_s * (∑ α : Fin 4, u₀ α * w_dir α)
    rw [hκ_eq_α]
    linarith
  -- Perturbation from `p₀` to `q ∈ closedBall p₀ (2 * r_ball)`
  refine ⟨?_, ?_⟩
  · have hsign :
        (∑ α : Fin 4, ∑ β : Fin 4,
          (g4 q)⁻¹ α β * pderivE4 α (capHeight4 g4 τ p₀ c_0 η) q *
            pderivE4 β (capHeight4 g4 τ p₀ c_0 η) q) =
        ∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * V_vec α * V_vec β := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      have hα := hV_eq_neg_dH α
      have hβ := hV_eq_neg_dH β
      have hα' : pderivE4 α (capHeight4 g4 τ p₀ c_0 η) q = - V_vec α := by linarith
      have hβ' : pderivE4 β (capHeight4 g4 τ p₀ c_0 η) q = - V_vec β := by linarith
      rw [hα', hβ']; ring
    rw [hsign]
    have hdiff_split :
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * V_vec α * V_vec β) -
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * V₀_vec α * V₀_vec β) =
        (∑ α : Fin 4, ∑ β : Fin 4, ((g4 q)⁻¹ α β - (g4 p₀)⁻¹ α β) * V_vec α * V_vec β) +
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * (V_vec α - V₀_vec α) * V_vec β) +
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * V₀_vec α * (V_vec β - V₀_vec β)) := by
      simp only [Fin.sum_univ_four]; ring
    have hterm1 :
        |∑ α : Fin 4, ∑ β : Fin 4, ((g4 q)⁻¹ α β - (g4 p₀)⁻¹ α β) * V_vec α * V_vec β| ≤
        E_pert q * (2 * M_V0_bd + 1) ^ 2 := by
      have hV_α : ∀ α : Fin 4, |V_vec α| ≤ 2 * M_V0_bd + 1 := fun α =>
        le_trans (Finset.single_le_sum (f := fun μ => |V_vec μ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α)) hV_sum_le
      calc |∑ α : Fin 4, ∑ β : Fin 4, ((g4 q)⁻¹ α β - (g4 p₀)⁻¹ α β) * V_vec α * V_vec β|
          ≤ ∑ α : Fin 4, ∑ β : Fin 4, |(g4 q)⁻¹ α β - (g4 p₀)⁻¹ α β| * (2 * M_V0_bd + 1) * (2 * M_V0_bd + 1) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hV_α α) (abs_nonneg _))
              (hV_α β) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by linarith only [hM_V0_pos]))
        _ = (∑ α : Fin 4, ∑ β : Fin 4, |(g4 q)⁻¹ α β - (g4 p₀)⁻¹ α β|) * (2 * M_V0_bd + 1) ^ 2 := by
            simp only [Fin.sum_univ_four]; ring
        _ ≤ E_pert q * (2 * M_V0_bd + 1) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            dsimp [E_pert]
            have h1 : 0 ≤ ∑ α : Fin 4, |pderivE4 α τ q - pderivE4 α τ p₀| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            have h2 : 0 ≤ ∑ α : Fin 4, |observerU4 g4 τ q α - u₀ α| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith only [h1, h2]
    have hG_entry : ∀ α β : Fin 4, |(g4 p₀)⁻¹ α β| ≤ G_max := fun α β => by
      have h1 : |(g4 p₀)⁻¹ α β| ≤ ∑ ν : Fin 4, |(g4 p₀)⁻¹ α ν| :=
        Finset.single_le_sum (f := fun ν => |(g4 p₀)⁻¹ α ν|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)
      have h2 : ∑ ν : Fin 4, |(g4 p₀)⁻¹ α ν| ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |(g4 p₀)⁻¹ μ ν| :=
        Finset.single_le_sum (f := fun μ => ∑ ν : Fin 4, |(g4 p₀)⁻¹ μ ν|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ α)
      dsimp [G_max]; linarith only [h1, h2]
    have hterm2 :
        |∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * (V_vec α - V₀_vec α) * V_vec β| ≤
        G_max * E_pert q * (2 * M_V0_bd + 1) := by
      calc |∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * (V_vec α - V₀_vec α) * V_vec β|
          ≤ ∑ α : Fin 4, ∑ β : Fin 4, G_max * |V_vec α - V₀_vec α| * |V_vec β| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hG_entry α β) (abs_nonneg _)) (abs_nonneg _)
        _ = G_max * (∑ α : Fin 4, |V_vec α - V₀_vec α|) * (∑ β : Fin 4, |V_vec β|) := by
            simp only [Fin.sum_univ_four]; ring
        _ ≤ G_max * E_pert q * (2 * M_V0_bd + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdτ_diff_le (le_of_lt hG_max_pos))
              hV_sum_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (le_of_lt hG_max_pos) (le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hdτ_diff_le))
    have hterm3 :
        |∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * V₀_vec α * (V_vec β - V₀_vec β)| ≤
        G_max * E_pert q * (2 * M_V0_bd + 1) := by
      have hV0_le_2 : ∑ α : Fin 4, |V₀_vec α| ≤ 2 * M_V0_bd + 1 := by linarith only [hV0_sum_le, hM_V0_pos]
      calc |∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * V₀_vec α * (V_vec β - V₀_vec β)|
          ≤ ∑ α : Fin 4, ∑ β : Fin 4, G_max * |V₀_vec α| * |V_vec β - V₀_vec β| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hG_entry α β) (abs_nonneg _)) (abs_nonneg _)
        _ = G_max * (∑ β : Fin 4, |V_vec β - V₀_vec β|) * (∑ α : Fin 4, |V₀_vec α|) := by
            simp only [Fin.sum_univ_four]; ring
        _ ≤ G_max * E_pert q * (2 * M_V0_bd + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdτ_diff_le (le_of_lt hG_max_pos))
              hV0_le_2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (le_of_lt hG_max_pos) (le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hdτ_diff_le))
    have htot_err :
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * V_vec α * V_vec β) -
        (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * V₀_vec α * V₀_vec β) ≤ μ_neg := by
      rw [hdiff_split]
      have h1 := le_abs_self (∑ α : Fin 4, ∑ β : Fin 4, ((g4 q)⁻¹ α β - (g4 p₀)⁻¹ α β) * V_vec α * V_vec β)
      have h2 := le_abs_self (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * (V_vec α - V₀_vec α) * V_vec β)
      have h3 := le_abs_self (∑ α : Fin 4, ∑ β : Fin 4, (g4 p₀)⁻¹ α β * V₀_vec α * (V_vec β - V₀_vec β))
      have hε_bd : ε_target ≤ μ_neg / ((2 * M_V0_bd + 1) ^ 2 + 2 * G_max * (2 * M_V0_bd + 1) + 1) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hm := (le_div_iff₀ (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hG_max_pos]) (by linarith only [hM_V0_pos]))) zero_lt_one)).mp (le_trans (le_of_lt hE_lt) hε_bd)
      have hE_nn : 0 ≤ E_pert q := by
        dsimp [E_pert]
        exact add_nonneg (add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have h_id : E_pert q * ((2 * M_V0_bd + 1) ^ 2 + 2 * G_max * (2 * M_V0_bd + 1) + 1) -
          (E_pert q * (2 * M_V0_bd + 1) ^ 2 + 2 * (G_max * E_pert q * (2 * M_V0_bd + 1))) = E_pert q := by ring
      linarith only [h1, h2, h3, hterm1, hterm2, hterm3, hm, hE_nn, h_id]
    linarith only [htot_err, hV0_quad_p₀, hμ_neg_pos]
  · simp_rw [hV_eq_neg_dH]
    have hdiff_u :
        (∑ α : Fin 4, observerU4 g4 τ q α * V_vec α) - (∑ α : Fin 4, u₀ α * V₀_vec α) =
        (∑ α : Fin 4, (observerU4 g4 τ q α - u₀ α) * V_vec α) +
        (∑ α : Fin 4, u₀ α * (V_vec α - V₀_vec α)) := by
      simp only [Fin.sum_univ_four]; ring
    have hU_entry : ∀ α : Fin 4, |u₀ α| ≤ U_max := fun α => by
      have h1 : |u₀ α| ≤ ∑ μ : Fin 4, |u₀ μ| :=
        Finset.single_le_sum (f := fun μ => |u₀ μ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α)
      dsimp [U_max]; linarith only [h1]
    have hu1 :
        |∑ α : Fin 4, (observerU4 g4 τ q α - u₀ α) * V_vec α| ≤ E_pert q * (2 * M_V0_bd + 1) := by
      have hV_α : ∀ α : Fin 4, |V_vec α| ≤ 2 * M_V0_bd + 1 := fun α =>
        le_trans (Finset.single_le_sum (f := fun μ => |V_vec μ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α)) hV_sum_le
      calc |∑ α : Fin 4, (observerU4 g4 τ q α - u₀ α) * V_vec α|
          ≤ ∑ α : Fin 4, |observerU4 g4 τ q α - u₀ α| * (2 * M_V0_bd + 1) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hV_α α) (abs_nonneg _)
        _ = (∑ α : Fin 4, |observerU4 g4 τ q α - u₀ α|) * (2 * M_V0_bd + 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ E_pert q * (2 * M_V0_bd + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hM_V0_pos])
            dsimp [E_pert]
            have h1 : 0 ≤ ∑ α : Fin 4, ∑ β : Fin 4, |(g4 q)⁻¹ α β - (g4 p₀)⁻¹ α β| :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
            have h2 : 0 ≤ ∑ α : Fin 4, |pderivE4 α τ q - pderivE4 α τ p₀| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith only [h1, h2]
    have hu2 :
        |∑ α : Fin 4, u₀ α * (V_vec α - V₀_vec α)| ≤ U_max * E_pert q := by
      calc |∑ α : Fin 4, u₀ α * (V_vec α - V₀_vec α)|
          ≤ ∑ α : Fin 4, U_max * |V_vec α - V₀_vec α| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hU_entry α) (abs_nonneg _)
        _ = U_max * (∑ α : Fin 4, |V_vec α - V₀_vec α|) := (Finset.mul_sum _ _ _).symm
        _ ≤ U_max * E_pert q := mul_le_mul_of_nonneg_left hdτ_diff_le (le_of_lt hU_max_pos)
    have hε_bd : ε_target ≤ μ_pos / (U_max + 2 * M_V0_bd + 1) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hm := (le_div_iff₀ (by linarith only [hU_max_pos, hM_V0_pos])).mp
      (le_trans (le_of_lt hE_lt) hε_bd)
    have hE_nn : 0 ≤ E_pert q := by
      dsimp [E_pert]
      exact add_nonneg (add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hlow1 := (abs_le.mp hu1).1
    have hlow2 := (abs_le.mp hu2).1
    have h_id : E_pert q * (U_max + 2 * M_V0_bd + 1) -
        (E_pert q * (2 * M_V0_bd + 1) + U_max * E_pert q) = 0 := by ring
    linarith only [hV0_u_p₀, hdiff_u, hlow1, hlow2, hm, h_id, hμ_pos_pos]


lemma riemannCov4_eq_zero_of_riemann4_eq_zero
    {g4 : Sym2Field4} {z : SpacetimePt4}
    (h : ∀ ρ σ α β : Fin 4, riemann4 g4 z ρ σ α β = 0) :
    ∀ τ' σ α β : Fin 4, riemannCov4 g4 z τ' σ α β = 0 := by
  intro τ' σ α β
  unfold riemannCov4
  simp [h]

lemma straightChord_wide_and_mem_ball4
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    {p₀ : SpacetimePt4} {r_ball : ℝ}
    (hball_U : Metric.closedBall p₀ (2 * r_ball) ⊆ U)
    {R_rad : ℝ} (hR_le : R_rad ≤ r_ball)
    {z q₁ : SpacetimePt4}
    (hz_ball : z ∈ Metric.closedBall p₀ R_rad)
    (hq₁_ball : q₁ ∈ Metric.closedBall p₀ R_rad)
    {ε₁ : ℝ}
    (hchord_fut : ∀ y ∈ Metric.closedBall p₀ R_rad,
      0 ≤ ∑ α : Fin 4, pderivE4 α τ y * (q₁ - z) α)
    (hchord_wide : ∀ y ∈ Metric.closedBall p₀ R_rad,
      dotProduct (fun α => (q₁ - z) α) ((g4 y).mulVec (fun α => (q₁ - z) α)) ≤
        ε₁ ^ 2 * (∑ α : Fin 4, pderivE4 α τ y * (q₁ - z) α) ^ 2) :
    let γ₁ : ℝ → SpacetimePt4 := fun u => (1 - u) • z + u • q₁
    ContDiffOn ℝ 1 γ₁ (Icc (0 : ℝ) 1) ∧
    MapsTo γ₁ (Icc (0 : ℝ) 1) U ∧
    γ₁ 0 = z ∧
    γ₁ 1 = q₁ ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ₁ u) * derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u) ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      dotProduct (fun α => derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u)
        ((g4 (γ₁ u)).mulVec (fun α => derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u)) ≤
      ε₁ ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ₁ u) * derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u) ^ 2) := by
  intro γ₁
  have _ := hU; have _ := hτ_cd
  have hγ₁_cd : ContDiff ℝ 1 γ₁ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hγ₁_in_R : ∀ u ∈ Icc (0 : ℝ) 1, γ₁ u ∈ Metric.closedBall p₀ R_rad :=
    fun u hu => convex_closedBall p₀ R_rad hz_ball hq₁_ball (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have hR_sub_U : Metric.closedBall p₀ R_rad ⊆ U :=
    subset_trans (Metric.closedBall_subset_closedBall (by linarith [Metric.nonempty_closedBall.mp ⟨z, hz_ball⟩]))
      hball_U
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
      derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u = (q₁ - z) α := by
    intro u hu α
    have hfun : (fun r : ℝ => γ₁ r α) = fun r : ℝ => (1 - r) * z α + r * q₁ α := by
      ext r; dsimp [γ₁]
    rw [hfun]
    have hd : HasDerivAt (fun r : ℝ => (1 - r) * z α + r * q₁ α) ((q₁ - z) α) u := by
      have h1 := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).mul_const (z α)).fun_add
        ((hasDerivAt_id u).mul_const (q₁ α))
      exact h1.congr_deriv (by rw [PiLp.sub_apply]; ring)
    exact hd.hasDerivWithinAt.derivWithin (hud u hu)
  refine ⟨hγ₁_cd.contDiffOn, fun u hu => hR_sub_U (hγ₁_in_R u hu),
    by dsimp [γ₁]; simp, by dsimp [γ₁]; simp, fun u hu => ?_, fun u hu => ?_⟩
  · simp_rw [hderiv u hu]; exact hchord_fut (γ₁ u) (hγ₁_in_R u hu)
  · simp_rw [hderiv u hu]; exact hchord_wide (γ₁ u) (hγ₁_in_R u hu)

lemma exists_ball_lip_and_taylor_tau4
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    {p₀ : SpacetimePt4} {r_ball : ℝ} (hr_ball_pos : 0 < r_ball)
    (hball_U : Metric.closedBall p₀ (2 * r_ball) ⊆ U) :
    let B_0 := Metric.closedBall p₀ r_ball
    ∃ (C_g M_g4 L_dτ M_dτ : ℝ),
      0 ≤ C_g ∧ 0 < M_g4 ∧ 0 ≤ L_dτ ∧ 0 < M_dτ ∧
      (∀ y ∈ B_0, ∀ ξ : SpacetimePt4,
        |dotProduct (fun α => ξ α) ((g4 y).mulVec (fun α => ξ α)) -
         dotProduct (fun α => ξ α) ((g4 p₀).mulVec (fun α => ξ α))| ≤
        C_g * ‖y - p₀‖ * ‖ξ‖ ^ 2) ∧
      (∀ y ∈ B_0, ∀ ξ₁ ξ₂ : SpacetimePt4,
        |dotProduct (fun α => ξ₁ α) ((g4 y).mulVec (fun α => ξ₁ α)) -
         dotProduct (fun α => ξ₂ α) ((g4 y).mulVec (fun α => ξ₂ α))| ≤
        M_g4 * (‖ξ₁‖ + ‖ξ₂‖) * ‖ξ₁ - ξ₂‖) ∧
      (∀ y ∈ B_0, ∀ ξ : SpacetimePt4,
        |∑ α : Fin 4, (pderivE4 α τ y - pderivE4 α τ p₀) * ξ α| ≤
        L_dτ * ‖y - p₀‖ * ‖ξ‖) ∧
      (∀ y ∈ B_0, ∀ w_q : SpacetimePt4,
        |∑ α : Fin 4, pderivE4 α τ y * w_q α| ≤ M_dτ * ‖w_q‖) ∧
      (∀ z ∈ B_0,
        |(τ p₀ - τ z) - ∑ α : Fin 4, pderivE4 α τ p₀ * (p₀ - z) α| ≤ L_dτ * ‖p₀ - z‖ ^ 2) := by
  intro B_0_out
  let B_0 : Set SpacetimePt4 := Metric.closedBall p₀ r_ball
  have hB_0_cpt : IsCompact B_0 := isCompact_closedBall p₀ r_ball
  have hB_0_U : B_0 ⊆ U :=
    subset_trans (Metric.closedBall_subset_closedBall (by linarith)) hball_U
  have hB_0_ne : B_0.Nonempty := ⟨p₀, Metric.mem_closedBall_self (le_of_lt hr_ball_pos)⟩
  -- Lipschitz and supremum bounds on `B_0`
  have hdτ2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (pderivE4 α τ) U :=
    fun α => contDiffOn_pderivE4 hU (n := 2) hτ_cd α
  have hg_lip_ex : ∀ α β : Fin 4, ∃ K_g : ℝ≥0,
      LipschitzOnWith K_g (fun q => g4 q α β) B_0 :=
    fun α β => exists_lipschitzOnWith_compact_of_contDiffOn hU ((hg4 α β).of_le (by decide))
      hB_0_cpt hB_0_U
  choose K_g hK_g using hg_lip_ex
  let C_g : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, (K_g α β : ℝ)
  have hC_g_nn : 0 ≤ C_g := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hg_quad_lip : ∀ y ∈ B_0, ∀ ξ : SpacetimePt4,
      |dotProduct (fun α => ξ α) ((g4 y).mulVec (fun α => ξ α)) -
       dotProduct (fun α => ξ α) ((g4 p₀).mulVec (fun α => ξ α))| ≤
      C_g * ‖y - p₀‖ * ‖ξ‖ ^ 2 := by
    intro y hy ξ
    have hp₀_B : p₀ ∈ B_0 := Metric.mem_closedBall_self (le_of_lt hr_ball_pos)
    have h1 :
        dotProduct (fun α => ξ α) ((g4 y).mulVec (fun α => ξ α)) -
        dotProduct (fun α => ξ α) ((g4 p₀).mulVec (fun α => ξ α)) =
        ∑ α : Fin 4, ∑ β : Fin 4, (g4 y α β - g4 p₀ α β) * ξ α * ξ β := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    rw [h1]
    calc |∑ α : Fin 4, ∑ β : Fin 4, (g4 y α β - g4 p₀ α β) * ξ α * ξ β|
        ≤ ∑ α : Fin 4, ∑ β : Fin 4, ((K_g α β : ℝ) * ‖y - p₀‖) * ‖ξ‖ * ‖ξ‖ := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
          rw [abs_mul, abs_mul]
          have hd : |g4 y α β - g4 p₀ α β| ≤ (K_g α β : ℝ) * ‖y - p₀‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using (hK_g α β).dist_le_mul y hy p₀ hp₀_B
          have hξα : |ξ α| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ α
          have hξβ : |ξ β| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ β
          exact mul_le_mul (mul_le_mul hd hξα (abs_nonneg _) (by positivity))
            hξβ (abs_nonneg _) (by positivity)
      _ = C_g * ‖y - p₀‖ * ‖ξ‖ ^ 2 := by dsimp [C_g]; simp only [Fin.sum_univ_four]; ring
  obtain ⟨M_g0, hM_g0⟩ := hB_0_cpt.exists_bound_of_continuousOn
    (continuousOn_finsetSum Finset.univ fun α _ =>
      continuousOn_finsetSum Finset.univ fun β _ => ((hg4 α β).continuousOn.mono hB_0_U).abs)
  let M_g4 : ℝ := max 1 M_g0
  have hM_g4_pos : 0 < M_g4 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_vec_pert : ∀ y ∈ B_0, ∀ ξ₁ ξ₂ : SpacetimePt4,
      |dotProduct (fun α => ξ₁ α) ((g4 y).mulVec (fun α => ξ₁ α)) -
       dotProduct (fun α => ξ₂ α) ((g4 y).mulVec (fun α => ξ₂ α))| ≤
      M_g4 * (‖ξ₁‖ + ‖ξ₂‖) * ‖ξ₁ - ξ₂‖ := by
    intro y hy ξ₁ ξ₂
    have hsum_g : ∑ α : Fin 4, ∑ β : Fin 4, |g4 y α β| ≤ M_g4 := by
      have h1 := hM_g0 y hy
      rw [Real.norm_eq_abs] at h1
      exact le_trans (le_abs_self _) (le_trans h1 (le_max_right _ _))
    have h1 :
        dotProduct (fun α => ξ₁ α) ((g4 y).mulVec (fun α => ξ₁ α)) -
        dotProduct (fun α => ξ₂ α) ((g4 y).mulVec (fun α => ξ₂ α)) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          g4 y α β * ((ξ₁ - ξ₂) α * ξ₁ β + ξ₂ α * (ξ₁ - ξ₂) β) := by
      simp only [dotProduct, Matrix.mulVec, PiLp.sub_apply, Fin.sum_univ_four]; ring
    rw [h1]
    calc |∑ α : Fin 4, ∑ β : Fin 4, g4 y α β * ((ξ₁ - ξ₂) α * ξ₁ β + ξ₂ α * (ξ₁ - ξ₂) β)|
        ≤ ∑ α : Fin 4, ∑ β : Fin 4, |g4 y α β| * ((‖ξ₁‖ + ‖ξ₂‖) * ‖ξ₁ - ξ₂‖) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have ha : |(ξ₁ - ξ₂) α * ξ₁ β| ≤ ‖ξ₁ - ξ₂‖ * ‖ξ₁‖ := by
            rw [abs_mul]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ₁ - ξ₂) α)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ₁ β) (abs_nonneg _) (norm_nonneg _)
          have hb : |ξ₂ α * (ξ₁ - ξ₂) β| ≤ ‖ξ₂‖ * ‖ξ₁ - ξ₂‖ := by
            rw [abs_mul]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ₂ α)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ₁ - ξ₂) β) (abs_nonneg _) (norm_nonneg _)
          have hab := abs_add_le ((ξ₁ - ξ₂) α * ξ₁ β) (ξ₂ α * (ξ₁ - ξ₂) β)
          linarith
      _ = (∑ α : Fin 4, ∑ β : Fin 4, |g4 y α β|) * ((‖ξ₁‖ + ‖ξ₂‖) * ‖ξ₁ - ξ₂‖) := by
          simp only [Fin.sum_univ_four]; ring
      _ ≤ M_g4 * (‖ξ₁‖ + ‖ξ₂‖) * ‖ξ₁ - ξ₂‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hsum_g (by positivity)
  have hdτ_lip_ex : ∀ α : Fin 4, ∃ K_d : ℝ≥0,
      LipschitzOnWith K_d (pderivE4 α τ) B_0 :=
    fun α => exists_lipschitzOnWith_compact_of_contDiffOn hU ((hdτ2 α).of_le (by decide))
      hB_0_cpt hB_0_U
  choose K_dτ hK_dτ using hdτ_lip_ex
  let L_dτ : ℝ := ∑ α : Fin 4, (K_dτ α : ℝ)
  have hL_dτ_nn : 0 ≤ L_dτ := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hdτ_vec_lip : ∀ y ∈ B_0, ∀ ξ : SpacetimePt4,
      |∑ α : Fin 4, (pderivE4 α τ y - pderivE4 α τ p₀) * ξ α| ≤
      L_dτ * ‖y - p₀‖ * ‖ξ‖ := by
    intro y hy ξ
    have hp₀_B : p₀ ∈ B_0 := Metric.mem_closedBall_self (le_of_lt hr_ball_pos)
    calc |∑ α : Fin 4, (pderivE4 α τ y - pderivE4 α τ p₀) * ξ α|
        ≤ ∑ α : Fin 4, ((K_dτ α : ℝ) * ‖y - p₀‖) * ‖ξ‖ := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
          rw [abs_mul]
          have hd : |pderivE4 α τ y - pderivE4 α τ p₀| ≤ (K_dτ α : ℝ) * ‖y - p₀‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using (hK_dτ α).dist_le_mul y hy p₀ hp₀_B
          exact mul_le_mul hd (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ α)
            (abs_nonneg _) (by positivity)
      _ = L_dτ * ‖y - p₀‖ * ‖ξ‖ := by dsimp [L_dτ]; simp only [Fin.sum_univ_four]; ring
  obtain ⟨M_dτ0, hM_dτ0⟩ := hB_0_cpt.exists_bound_of_continuousOn
    (continuousOn_finsetSum Finset.univ fun α _ => ((hdτ2 α).continuousOn.mono hB_0_U).abs)
  let M_dτ : ℝ := max 1 M_dτ0
  have hM_dτ_pos : 0 < M_dτ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdτ_vec_pert : ∀ y ∈ B_0, ∀ w_q : SpacetimePt4,
      |∑ α : Fin 4, pderivE4 α τ y * w_q α| ≤ M_dτ * ‖w_q‖ := by
    intro y hy w_q
    have h1 : ∑ α : Fin 4, |pderivE4 α τ y| ≤ M_dτ := by
      have hm := hM_dτ0 y hy
      rw [Real.norm_eq_abs] at hm
      exact le_trans (le_abs_self _) (le_trans hm (le_max_right _ _))
    calc |∑ α : Fin 4, pderivE4 α τ y * w_q α|
        ≤ ∑ α : Fin 4, |pderivE4 α τ y| * ‖w_q‖ := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w_q α) (abs_nonneg _)
      _ = (∑ α : Fin 4, |pderivE4 α τ y|) * ‖w_q‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ M_dτ * ‖w_q‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  -- Taylor remainder of `τ` on `B_0`
  have hτ_taylor : ∀ z ∈ B_0,
      |(τ p₀ - τ z) - ∑ α : Fin 4, pderivE4 α τ p₀ * (p₀ - z) α| ≤ L_dτ * ‖p₀ - z‖ ^ 2 := by
    intro z hz
    have hp₀_B : p₀ ∈ B_0 := Metric.mem_closedBall_self (le_of_lt hr_ball_pos)
    let σ : ℝ → SpacetimePt4 := fun t => (1 - t) • z + t • p₀
    have hσ_in : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ B_0 :=
      fun t ht => convex_closedBall p₀ r_ball hz hp₀_B (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let g_lin : ℝ → ℝ := fun t => τ (σ t) - t * (∑ α : Fin 4, pderivE4 α τ p₀ * (p₀ - z) α)
    have hσ_deriv : ∀ t : ℝ, HasDerivAt σ (p₀ - z) t := by
      intro t
      have h1 := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const z).add
        ((hasDerivAt_id t).smul_const p₀)
      refine h1.congr_deriv ?_
      ext α; simp; ring
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g_lin (∑ α : Fin 4, (pderivE4 α τ (σ t) - pderivE4 α τ p₀) * (p₀ - z) α) t := by
      intro t ht
      have hτ_d : DifferentiableAt ℝ τ (σ t) :=
        differentiableAt_of_contDiffOn hU (by decide) hτ_cd (hB_0_U (hσ_in t ht))
      have hcomp : HasDerivAt (fun r => τ (σ r)) (fderiv ℝ τ (σ t) (p₀ - z)) t :=
        hτ_d.hasFDerivAt.comp_hasDerivAt t (hσ_deriv t)
      have hdecomp : fderiv ℝ τ (σ t) (p₀ - z) =
          ∑ α : Fin 4, pderivE4 α τ (σ t) * (p₀ - z) α := by
        have hv : p₀ - z = ∑ α : Fin 4, ((p₀ - z) α) • basisE4 α := by
          ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rw [hdecomp] at hcomp
      have hsub := hcomp.fun_sub
        (((hasDerivAt_id t).mul_const (∑ α : Fin 4, pderivE4 α τ p₀ * (p₀ - z) α)).congr_deriv (one_mul _))
      refine hsub.congr_deriv ?_
      simp only [Fin.sum_univ_four]; ring
    let K_bd : ℝ := L_dτ * ‖p₀ - z‖ ^ 2
    have hslope_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        |∑ α : Fin 4, (pderivE4 α τ (σ t) - pderivE4 α τ p₀) * (p₀ - z) α| ≤ K_bd := by
      intro t ht
      have hσ_diff : σ t - p₀ = (1 - t) • (z - p₀) := by
        ext α; dsimp [σ]; ring
      have hσ_norm : ‖σ t - p₀‖ ≤ ‖p₀ - z‖ := by
        rw [hσ_diff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), norm_sub_rev]
        simpa using mul_le_mul_of_nonneg_right (show 1 - t ≤ 1 by linarith [ht.1]) (norm_nonneg (p₀ - z))
      calc |∑ α : Fin 4, (pderivE4 α τ (σ t) - pderivE4 α τ p₀) * (p₀ - z) α|
          ≤ L_dτ * ‖σ t - p₀‖ * ‖p₀ - z‖ := hdτ_vec_lip (σ t) (hσ_in t ht) (p₀ - z)
        _ ≤ L_dτ * ‖p₀ - z‖ * ‖p₀ - z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_norm hL_dτ_nn) (norm_nonneg _)
        _ = K_bd := by dsimp [K_bd]; ring
    have hmono_plus : MonotoneOn (fun t => g_lin t + K_bd * t) (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => ((hg_deriv t ht).fun_add ((hasDerivAt_id t).const_mul K_bd)).continuousAt.continuousWithinAt)
        (fun t ht => (((hg_deriv t (interior_subset ht)).fun_add
          ((hasDerivAt_id t).const_mul K_bd)).differentiableAt.differentiableWithinAt))
        fun t ht => ?_
      have ht' := interior_subset ht
      have hd := ((hg_deriv t ht').fun_add (((hasDerivAt_id t).const_mul K_bd).congr_deriv (mul_one _))).deriv
      change 0 ≤ deriv (fun i => g_lin i + K_bd * id i) t
      rw [hd]
      linarith [(abs_le.mp (hslope_bd t ht')).1]
    have hanti_minus : AntitoneOn (fun t => g_lin t - K_bd * t) (Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht => ((hg_deriv t ht).fun_sub ((hasDerivAt_id t).const_mul K_bd)).continuousAt.continuousWithinAt)
        (fun t ht => (((hg_deriv t (interior_subset ht)).fun_sub
          ((hasDerivAt_id t).const_mul K_bd)).differentiableAt.differentiableWithinAt))
        fun t ht => ?_
      have ht' := interior_subset ht
      have hd := ((hg_deriv t ht').fun_sub (((hasDerivAt_id t).const_mul K_bd).congr_deriv (mul_one _))).deriv
      change deriv (fun i => g_lin i - K_bd * id i) t ≤ 0
      rw [hd]
      linarith [(abs_le.mp (hslope_bd t ht')).2]
    have hle1 := hmono_plus ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hle2 := hanti_minus ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hg0 : g_lin 0 = τ z := by dsimp [g_lin, σ]; simp
    have hg1 : g_lin 1 = τ p₀ - ∑ α : Fin 4, pderivE4 α τ p₀ * (p₀ - z) α := by dsimp [g_lin, σ]; simp
    dsimp at hle1 hle2
    rw [hg0, hg1] at hle1 hle2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  exact ⟨C_g, M_g4, L_dτ, M_dτ, hC_g_nn, hM_g4_pos, hL_dτ_nn, hM_dτ_pos,
    hg_quad_lip, hg_vec_pert, hdτ_vec_lip, hdτ_vec_pert, hτ_taylor⟩

lemma riemann4_future_step_pos_tau4
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁)
    {Ω : Set SpacetimePt4}
    (hΩ_concat : ∀ (z q₁ : SpacetimePt4) (γ₁ : ℝ → SpacetimePt4),
      z ∈ U → 0 ≤ τ z → q₁ ∈ Ω →
      ContDiffOn ℝ 1 γ₁ (Icc (0 : ℝ) 1) →
      MapsTo γ₁ (Icc (0 : ℝ) 1) U →
      γ₁ 0 = z → γ₁ 1 = q₁ →
      (∀ u ∈ Icc (0 : ℝ) 1,
        0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ₁ u) * derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u) →
      (∀ u ∈ Icc (0 : ℝ) 1,
        dotProduct (fun α => derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u)
          ((g4 (γ₁ u)).mulVec (fun α => derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u)) ≤
        ε₁ ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ₁ u) * derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u) ^ 2) →
      z ∈ Ω)
    {p₀ : SpacetimePt4} (hp₀_U : p₀ ∈ U) (hτ_p₀_pos : 0 < τ p₀)
    (hp₀_cl : p₀ ∈ closure {q ∈ Ω | ∃ ρ σ α β : Fin 4, riemann4 g4 q ρ σ α β ≠ 0})
    (hmin_R : ∀ z ∈ Ω, τ z < τ p₀ → ∀ ρ σ α β : Fin 4, riemann4 g4 z ρ σ α β = 0) :
    False := by
  have hlor := hvac.lorentzian
  let S_raw : Set SpacetimePt4 := {q ∈ Ω | ∃ ρ σ α β : Fin 4, riemann4 g4 q ρ σ α β ≠ 0}
  let κ₀ : ℝ := timeGradNorm4 g4 τ p₀
  have hκ₀_pos : 0 < κ₀ := (observerU4_identities hlor htimelike hp₀_U).1
  let c_0 : ℝ := min 1 ((ε₁ ^ 2 * κ₀ ^ 2 / 60) ^ 2)
  have hc_0_pos : 0 < c_0 := lt_min zero_lt_one (sq_pos_of_pos (by positivity))
  have hc_0_le1 : c_0 ≤ 1 := min_le_left _ _
  have hsqrt_c0_le1 : Real.sqrt c_0 ≤ 1 := by simpa using Real.sqrt_le_sqrt hc_0_le1
  have hsqrt_c0_bd : Real.sqrt c_0 ≤ ε₁ ^ 2 * κ₀ ^ 2 / 60 := by
    have h1 := Real.sqrt_le_sqrt (min_le_right 1 ((ε₁ ^ 2 * κ₀ ^ 2 / 60) ^ 2))
    rwa [Real.sqrt_sq (by positivity)] at h1
  let α_s : ℝ := capSlope4 g4 τ p₀ c_0
  have hα_s_pos : 0 < α_s := div_pos hκ₀_pos (by positivity)
  let A_c : ℝ := 1 + c_0 / (1 + c_0)
  have hA_le2 : A_c ≤ 2 := by
    dsimp [A_c]
    have : c_0 / (1 + c_0) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hA_pos : 0 < A_c := by dsimp [A_c]; positivity
  have h_aperture : 1 / α_s ^ 2 - A_c / κ₀ ^ 2 ≤ ε₁ ^ 2 / 4 := by
    have hκ_ne : κ₀ ≠ 0 := ne_of_gt hκ₀_pos
    have hden_pos : 0 < 1 + 3 * Real.sqrt c_0 := by positivity
    have hsq_c0 : (Real.sqrt c_0) ^ 2 = c_0 := Real.sq_sqrt (le_of_lt hc_0_pos)
    have hc0_le_sqrt : c_0 ≤ Real.sqrt c_0 := by
      rw [← hsq_c0, sq]
      simpa using mul_le_mul_of_nonneg_left hsqrt_c0_le1 (Real.sqrt_nonneg c_0)
    have hfrac_nn : 0 ≤ c_0 / (1 + c_0) := by positivity
    have hnum_le : (1 + 3 * Real.sqrt c_0) ^ 2 - A_c ≤ (ε₁ ^ 2 / 4) * κ₀ ^ 2 := by
      have hid : (1 + 3 * Real.sqrt c_0) ^ 2 - A_c =
          6 * Real.sqrt c_0 + 9 * c_0 - c_0 / (1 + c_0) := by
        dsimp [A_c]; linear_combination 9 * hsq_c0
      rw [hid]
      linarith [hc0_le_sqrt, hfrac_nn, hsqrt_c0_bd]
    have hdiv_eq : 1 / α_s ^ 2 - A_c / κ₀ ^ 2 = ((1 + 3 * Real.sqrt c_0) ^ 2 - A_c) / κ₀ ^ 2 := by
      dsimp [α_s, capSlope4, κ₀]
      field_simp [hκ_ne, ne_of_gt hden_pos]
    rw [hdiv_eq, div_le_iff₀ (sq_pos_of_pos hκ₀_pos)]
    exact hnum_le
  obtain ⟨r_ball, c_M, hr_ball_pos, hc_M_pos, hball_U, hcoerc, hcap⟩ :=
    exists_capHeight4_ball hU hg4 hlor hτ_cd htimelike hp₀_U hc_0_pos
  let B_0 : Set SpacetimePt4 := Metric.closedBall p₀ r_ball
  obtain ⟨C_g, M_g4, L_dτ, M_dτ, hC_g_nn, hM_g4_pos, hL_dτ_nn, hM_dτ_pos,
      hg_quad_lip, hg_vec_pert, hdτ_vec_lip, hdτ_vec_pert, hτ_taylor⟩ :=
    exists_ball_lip_and_taylor_tau4 hU hg4 hτ_cd hr_ball_pos hball_U
  -- Choose `h_base`, `η`, and `δ_q`
  let K_rad : ℝ := 3 / (α_s * Real.sqrt c_M)
  have hK_rad_pos : 0 < K_rad := div_pos (by norm_num) (mul_pos hα_s_pos (Real.sqrt_pos.mpr hc_M_pos))
  let h_base : ℝ :=
    min (τ p₀ / 2)
      (min (r_ball / (2 * K_rad))
        (min (1 / (8 * (L_dτ + 1) * K_rad ^ 2))
          (min ((ε₁ ^ 2 * κ₀ ^ 2) / (64 * (L_dτ + 1) * K_rad ^ 2))
            ((ε₁ ^ 2) / (16 * (C_g + 1) * K_rad ^ 3)))))
  have hh_base_pos : 0 < h_base :=
    lt_min (half_pos hτ_p₀_pos)
      (lt_min (div_pos hr_ball_pos (by positivity))
        (lt_min (div_pos zero_lt_one (by positivity))
          (lt_min (div_pos (by positivity) (by positivity))
            (div_pos (by positivity) (by positivity)))))
  have hh_le_tau : h_base ≤ τ p₀ / 2 := min_le_left _ _
  have hh_le_r : K_rad * h_base ≤ r_ball / 2 := by
    have h1 : h_base ≤ r_ball / (2 * K_rad) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * K_rad)).mp h1
    linarith
  have hh_L1 : L_dτ * K_rad ^ 2 * h_base ≤ 1 / 8 := by
    have h1 : h_base ≤ 1 / (8 * (L_dτ + 1) * K_rad ^ 2) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hm := (le_div_iff₀ (by positivity : 0 < 8 * (L_dτ + 1) * K_rad ^ 2)).mp h1
    have hnn : 0 ≤ 8 * K_rad ^ 2 * h_base := by positivity
    have hid : h_base * (8 * (L_dτ + 1) * K_rad ^ 2) - 8 * (L_dτ * K_rad ^ 2 * h_base) =
        8 * K_rad ^ 2 * h_base := by ring
    linarith only [hm, hnn, hid]
  have hh_L2 : L_dτ * K_rad ^ 2 * h_base ≤ (ε₁ ^ 2 * κ₀ ^ 2) / 64 := by
    have h1 : h_base ≤ (ε₁ ^ 2 * κ₀ ^ 2) / (64 * (L_dτ + 1) * K_rad ^ 2) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hm := (le_div_iff₀ (by positivity : 0 < 64 * (L_dτ + 1) * K_rad ^ 2)).mp h1
    have hnn : 0 ≤ 64 * K_rad ^ 2 * h_base := by positivity
    have hid : h_base * (64 * (L_dτ + 1) * K_rad ^ 2) - 64 * (L_dτ * K_rad ^ 2 * h_base) =
        64 * K_rad ^ 2 * h_base := by ring
    linarith only [hm, hnn, hid]
  have hh_Cg : C_g * K_rad ^ 3 * h_base ≤ ε₁ ^ 2 / 16 := by
    have h1 : h_base ≤ (ε₁ ^ 2) / (16 * (C_g + 1) * K_rad ^ 3) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hm := (le_div_iff₀ (by positivity : 0 < 16 * (C_g + 1) * K_rad ^ 3)).mp h1
    have hnn : 0 ≤ 16 * K_rad ^ 3 * h_base := by positivity
    have hid : h_base * (16 * (C_g + 1) * K_rad ^ 3) - 16 * (C_g * K_rad ^ 3 * h_base) =
        16 * K_rad ^ 3 * h_base := by ring
    linarith only [hm, hnn, hid]
  let τ_base : ℝ := τ p₀ - h_base
  have hτ_base_pos : 0 < τ_base := by dsimp [τ_base]; linarith
  have hτ_base_lt : τ_base < τ p₀ := by dsimp [τ_base]; linarith
  let t_cap : ℝ := min 1 ((ε₁ ^ 2 * α_s ^ 2) / 48)
  have ht_cap_pos : 0 < t_cap := lt_min zero_lt_one (by positivity)
  let η : ℝ := min (h_base / (6 * α_s)) (min (h_base / 6) ((t_cap * h_base) / (2 * α_s + 1)))
  have hη_pos : 0 < η :=
    lt_min (div_pos hh_base_pos (by positivity))
      (lt_min (div_pos hh_base_pos (by norm_num))
        (div_pos (mul_pos ht_cap_pos hh_base_pos) (by positivity)))
  have hη_le_α : 2 * α_s * η ≤ h_base / 3 := by
    have h1 : η ≤ h_base / (6 * α_s) := min_le_left _ _
    have hm := (le_div_iff₀ (by positivity : 0 < 6 * α_s)).mp h1
    linarith
  have hη_le_6 : η ≤ h_base / 6 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_sq_aper : ((h_base + (2 * α_s + 1) * η) / α_s) ^ 2 ≤ (1 / α_s ^ 2 + ε₁ ^ 2 / 16) * h_base ^ 2 := by
    let t_η : ℝ := ((2 * α_s + 1) * η) / h_base
    have ht_η_nn : 0 ≤ t_η := by dsimp [t_η]; positivity
    have ht_η_le_tcap : t_η ≤ t_cap := by
      dsimp [t_η]
      rw [div_le_iff₀ hh_base_pos]
      have h1 : η ≤ (t_cap * h_base) / (2 * α_s + 1) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hm := (le_div_iff₀ (by positivity : 0 < 2 * α_s + 1)).mp h1
      linarith
    have ht_η_le1 : t_η ≤ 1 := le_trans ht_η_le_tcap (min_le_left _ _)
    have ht_η_bd : 3 * t_η / α_s ^ 2 ≤ ε₁ ^ 2 / 16 := by
      rw [div_le_iff₀ (sq_pos_of_pos hα_s_pos)]
      have h2 : t_η ≤ (ε₁ ^ 2 * α_s ^ 2) / 48 := le_trans ht_η_le_tcap (min_le_right _ _)
      linarith
    have h_rew : (h_base + (2 * α_s + 1) * η) / α_s = ((1 + t_η) / α_s) * h_base := by
      dsimp [t_η]; field_simp [ne_of_gt hh_base_pos, ne_of_gt hα_s_pos]
    rw [h_rew, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_pow]
    have h1t : (1 + t_η) ^ 2 ≤ 1 + 3 * t_η := by
      have : t_η ^ 2 ≤ t_η := by rw [sq]; simpa using mul_le_mul_of_nonneg_left ht_η_le1 ht_η_nn
      have hid : (1 + t_η) ^ 2 = 1 + 2 * t_η + t_η ^ 2 := by ring
      linarith
    calc (1 + t_η) ^ 2 / α_s ^ 2 ≤ (1 + 3 * t_η) / α_s ^ 2 :=
          div_le_div_of_nonneg_right h1t (sq_nonneg _)
      _ = 1 / α_s ^ 2 + 3 * t_η / α_s ^ 2 := by ring
      _ ≤ 1 / α_s ^ 2 + ε₁ ^ 2 / 16 := by linarith
  obtain ⟨hH_cd, hH_p₀, hH_caus_ball⟩ := hcap η hη_pos
  let H_fn := capHeight4 g4 τ p₀ c_0 η
  -- Verify `hH_sub` and base-slice bound
  have hH_rad_bd : ∀ q : SpacetimePt4,
      τ_base ≤ τ q → - η ≤ H_fn q →
      ‖q - p₀‖ ≤ K_rad * h_base ∧
      dotProduct (fun α => (q - p₀) α) ((capMatrix4 g4 τ p₀ c_0).mulVec (fun α => (q - p₀) α)) ≤
        ((τ p₀ - τ q + (2 * α_s + 1) * η) / α_s) ^ 2 := by
    intro q hτq hHq
    let Q_q := dotProduct (fun α => (q - p₀) α) ((capMatrix4 g4 τ p₀ c_0).mulVec (fun α => (q - p₀) α))
    have hQ_ge : c_M * ‖q - p₀‖ ^ 2 ≤ Q_q := hcoerc (q - p₀)
    have hQ_nn : 0 ≤ Q_q := le_trans (by positivity) hQ_ge
    have h1 : α_s * Real.sqrt (η ^ 2 + Q_q) ≤ τ p₀ - τ q + (2 * α_s + 1) * η := by
      dsimp [H_fn, capHeight4] at hHq
      change - η ≤ 2 * α_s * η - (τ q - τ p₀) - α_s * Real.sqrt (η ^ 2 + Q_q) at hHq
      linarith
    have h2 : Real.sqrt (η ^ 2 + Q_q) ≤ (τ p₀ - τ q + (2 * α_s + 1) * η) / α_s := by
      rw [le_div_iff₀ hα_s_pos, mul_comm]; exact h1
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hQ_ub : Q_q ≤ ((τ p₀ - τ q + (2 * α_s + 1) * η) / α_s) ^ 2 := by
      linarith [sq_pos_of_pos hη_pos]
    have hrhs_le : τ p₀ - τ q + (2 * α_s + 1) * η ≤ 3 * h_base := by
      have : τ p₀ - τ q ≤ h_base := by dsimp [τ_base] at hτq; linarith
      linarith [hη_le_α, hη_le_6, hh_base_pos]
    have hnorm_le : α_s * Real.sqrt c_M * ‖q - p₀‖ ≤ 3 * h_base := by
      have h3 : Real.sqrt (c_M * ‖q - p₀‖ ^ 2) ≤ Real.sqrt (η ^ 2 + Q_q) :=
        Real.sqrt_le_sqrt (by linarith [sq_pos_of_pos hη_pos])
      rw [Real.sqrt_mul (le_of_lt hc_M_pos), Real.sqrt_sq (norm_nonneg _)] at h3
      calc α_s * Real.sqrt c_M * ‖q - p₀‖
          = α_s * (Real.sqrt c_M * ‖q - p₀‖) := by ring
        _ ≤ α_s * Real.sqrt (η ^ 2 + Q_q) := mul_le_mul_of_nonneg_left h3 (le_of_lt hα_s_pos)
        _ ≤ 3 * h_base := le_trans h1 hrhs_le
    have hnorm_div : ‖q - p₀‖ ≤ K_rad * h_base := by
      dsimp [K_rad]
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hα_s_pos (Real.sqrt_pos.mpr hc_M_pos))]
      linarith
    exact ⟨hnorm_div, hQ_ub⟩
  -- Choose `δ_q` and pick `q₁ ∈ S_raw` near `p₀`
  let δ_q : ℝ :=
    min r_ball
      (min (K_rad * h_base)
        (min (h_base / (16 * M_dτ))
          ((ε₁ ^ 2 * h_base) / (96 * M_g4 * K_rad))))
  have hδ_q_pos : 0 < δ_q :=
    lt_min hr_ball_pos
      (lt_min (mul_pos hK_rad_pos hh_base_pos)
        (lt_min (div_pos hh_base_pos (by positivity))
          (div_pos (by positivity) (by positivity))))
  have hO_nhds : Metric.ball p₀ δ_q ∩ (τ ⁻¹' Ioi τ_base) ∩ (H_fn ⁻¹' Ioi 0) ∈ nhds p₀ := by
    refine Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds p₀ hδ_q_pos) ?_) ?_
    · exact (hτ_cd.continuousOn.continuousAt (hU.mem_nhds hp₀_U)).eventually
        (Ioi_mem_nhds hτ_base_lt)
    · have hHp₀_pos : 0 < H_fn p₀ := by dsimp [H_fn]; rw [hH_p₀]; exact mul_pos hα_s_pos hη_pos
      exact (hH_cd.continuousOn.continuousAt (hU.mem_nhds hp₀_U)).eventually
        (Ioi_mem_nhds hHp₀_pos)
  obtain ⟨q₁, ⟨⟨hq₁_δ, hq₁_τ⟩, hq₁_H⟩, hq₁_S⟩ :=
    (mem_closure_iff_nhds.mp hp₀_cl) _ hO_nhds
  have hq₁_norm_δ : ‖q₁ - p₀‖ < δ_q := by simpa [Metric.mem_ball, dist_eq_norm] using hq₁_δ
  have hq₁_ball_r : q₁ ∈ Metric.ball p₀ r_ball := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hq₁_norm_δ (min_le_left _ _)
  have hq₁_Krad : q₁ ∈ Metric.closedBall p₀ (K_rad * h_base) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans (le_of_lt hq₁_norm_δ) (le_trans (min_le_right _ _) (min_le_left _ _))
  -- Apply `riemann4_eq_zero_local_cap` with `q_test := q₁`
  have hR_q₁_zero : ∀ ρ σ α β : Fin 4, riemann4 g4 q₁ ρ σ α β = 0 := by
    refine riemann4_eq_zero_local_cap hU hg4 hvac (hτ_cd.of_le (by decide)) htimelike
      hr_ball_pos hball_U (τ_base := τ_base) hH_cd
      (fun q _ hτq hHq => by
        have hbd := (hH_rad_bd q hτq (by linarith)).1
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [hh_le_r, hr_ball_pos])
      (fun q hq _ _ => hH_caus_ball q hq)
      ⟨η, hη_pos, fun z hz_2r hz_τ hz_H => ?_⟩
      hq₁_ball_r hq₁_τ hq₁_H
    -- Show `z ∈ Ω` via straight `ε₁`-wide chord to `q₁ ∈ Ω`, hence `riemannCov4 g4 z = 0`
    obtain ⟨hz_Krad_norm, hz_Q_ub⟩ := hH_rad_bd z (le_of_eq hz_τ.symm) hz_H
    rw [hz_τ, show τ p₀ - τ_base = h_base by dsimp [τ_base]; ring] at hz_Q_ub
    have hz_Krad : z ∈ Metric.closedBall p₀ (K_rad * h_base) := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hz_B0 : z ∈ B_0 :=
      Metric.closedBall_subset_closedBall (by linarith [hh_le_r, hr_ball_pos]) hz_Krad
    let v₀ : SpacetimePt4 := p₀ - z
    let w_q : SpacetimePt4 := q₁ - p₀
    let v : SpacetimePt4 := q₁ - z
    have hv_eq : v = v₀ + w_q := by dsimp [v, v₀, w_q]; abel
    have hv₀_norm : ‖v₀‖ ≤ K_rad * h_base := by simpa [v₀, norm_sub_rev] using hz_Krad_norm
    have hw_q_norm : ‖w_q‖ ≤ δ_q := le_of_lt hq₁_norm_δ
    have hv_norm : ‖v‖ ≤ 2 * K_rad * h_base := by
      rw [hv_eq]
      have hw_le : ‖w_q‖ ≤ K_rad * h_base :=
        le_trans hw_q_norm (le_trans (min_le_right _ _) (min_le_left _ _))
      calc ‖v₀ + w_q‖ ≤ ‖v₀‖ + ‖w_q‖ := norm_add_le _ _
        _ ≤ 2 * K_rad * h_base := by linarith
    -- Taylor bound on `dτ₀ · v₀`
    have hdτ0_v0_err : |h_base - ∑ α : Fin 4, pderivE4 α τ p₀ * v₀ α| ≤ L_dτ * (K_rad * h_base) ^ 2 := by
      have htay := hτ_taylor z hz_B0
      rw [hz_τ, show τ p₀ - τ_base = h_base by dsimp [τ_base]; ring] at htay
      exact le_trans htay (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hv₀_norm 2) hL_dτ_nn)
    have hdτ0_v0_lb : (7 / 8) * h_base ≤ ∑ α : Fin 4, pderivE4 α τ p₀ * v₀ α := by
      have h1 := (abs_le.mp hdτ0_v0_err).2
      have h2 : L_dτ * (K_rad * h_base) ^ 2 ≤ (1 / 8) * h_base := by
        have hm := mul_le_mul_of_nonneg_right hh_L1 (le_of_lt hh_base_pos)
        linarith [show L_dτ * (K_rad * h_base) ^ 2 = (L_dτ * K_rad ^ 2 * h_base) * h_base by ring]
      linarith
    have hdτ0_v0_sq_lb :
        h_base ^ 2 - (ε₁ ^ 2 * κ₀ ^ 2 / 32) * h_base ^ 2 ≤
          (∑ α : Fin 4, pderivE4 α τ p₀ * v₀ α) ^ 2 := by
      let S₀ := ∑ α : Fin 4, pderivE4 α τ p₀ * v₀ α
      let Δ := h_base - S₀
      have hΔ_abs : |Δ| ≤ (ε₁ ^ 2 * κ₀ ^ 2 / 64) * h_base := by
        dsimp [Δ, S₀]
        refine le_trans hdτ0_v0_err ?_
        have hm := mul_le_mul_of_nonneg_right hh_L2 (le_of_lt hh_base_pos)
        linarith [show L_dτ * (K_rad * h_base) ^ 2 = (L_dτ * K_rad ^ 2 * h_base) * h_base by ring]
      have hΔ_ub : Δ ≤ (ε₁ ^ 2 * κ₀ ^ 2 / 64) * h_base := (abs_le.mp hΔ_abs).2
      have hid : S₀ ^ 2 = h_base ^ 2 - 2 * h_base * Δ + Δ ^ 2 := by dsimp [Δ]; ring
      have hmul := mul_le_mul_of_nonneg_left hΔ_ub (by positivity : (0 : ℝ) ≤ 2 * h_base)
      linarith [sq_nonneg Δ]
    have hv₀_g0_ub :
        dotProduct (fun α => v₀ α) ((g4 p₀).mulVec (fun α => v₀ α)) ≤
        (3 / 8) * ε₁ ^ 2 * h_base ^ 2 := by
      have hQ_v0 : dotProduct (fun α => v₀ α) ((capMatrix4 g4 τ p₀ c_0).mulVec (fun α => v₀ α)) ≤
          (1 / α_s ^ 2 + ε₁ ^ 2 / 16) * h_base ^ 2 := by
        have hsym_q : dotProduct (fun α => v₀ α) ((capMatrix4 g4 τ p₀ c_0).mulVec (fun α => v₀ α)) =
            dotProduct (fun α => (z - p₀) α) ((capMatrix4 g4 τ p₀ c_0).mulVec (fun α => (z - p₀) α)) := by
          have hv0z : ∀ α : Fin 4, v₀ α = - (z - p₀) α := fun α => by dsimp [v₀]; simp [sub_eq_add_neg, add_comm]
          simp_rw [hv0z]
          dsimp [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
        rw [hsym_q]
        exact le_trans hz_Q_ub hη_sq_aper
      have hsplit_M :
          dotProduct (fun α => v₀ α) ((g4 p₀).mulVec (fun α => v₀ α)) =
          dotProduct (fun α => v₀ α) ((capMatrix4 g4 τ p₀ c_0).mulVec (fun α => v₀ α)) -
          (A_c / κ₀ ^ 2) * (∑ α : Fin 4, pderivE4 α τ p₀ * v₀ α) ^ 2 := by
        dsimp [capMatrix4, A_c, κ₀, dotProduct, Matrix.mulVec]
        simp only [Fin.sum_univ_four]; ring
      rw [hsplit_M]
      have hsub_lb :
          (A_c / κ₀ ^ 2) * (h_base ^ 2 - (ε₁ ^ 2 * κ₀ ^ 2 / 32) * h_base ^ 2) ≤
          (A_c / κ₀ ^ 2) * (∑ α : Fin 4, pderivE4 α τ p₀ * v₀ α) ^ 2 :=
        mul_le_mul_of_nonneg_left hdτ0_v0_sq_lb (by positivity)
      have hcancel :
          (A_c / κ₀ ^ 2) * (h_base ^ 2 - (ε₁ ^ 2 * κ₀ ^ 2 / 32) * h_base ^ 2) =
          (A_c / κ₀ ^ 2) * h_base ^ 2 - (A_c / 32) * ε₁ ^ 2 * h_base ^ 2 := by
        field_simp [ne_of_gt hκ₀_pos]
      rw [hcancel] at hsub_lb
      have hA32 : (A_c / 32) * ε₁ ^ 2 * h_base ^ 2 ≤ (1 / 16) * ε₁ ^ 2 * h_base ^ 2 := by
        have h1 : A_c / 32 ≤ 1 / 16 := by linarith [hA_le2]
        have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ε₁ ^ 2 * h_base ^ 2)
        linarith
      have hap_mul := mul_le_mul_of_nonneg_right h_aperture (sq_nonneg h_base)
      linarith
    -- Check chord inequalities on `closedBall p₀ (K_rad * h_base)`
    have hchord_checks :
        ∀ y ∈ Metric.closedBall p₀ (K_rad * h_base),
          (11 / 16) * h_base ≤ ∑ α : Fin 4, pderivE4 α τ y * v α ∧
          dotProduct (fun α => v α) ((g4 y).mulVec (fun α => v α)) ≤
            ε₁ ^ 2 * (∑ α : Fin 4, pderivE4 α τ y * v α) ^ 2 := by
      intro y hy_K
      have hy_norm : ‖y - p₀‖ ≤ K_rad * h_base := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_K
      have hy_B0 : y ∈ B_0 :=
        Metric.closedBall_subset_closedBall (by linarith [hh_le_r, hr_ball_pos]) hy_K
      have hdτ_y_v0 : (3 / 4) * h_base ≤ ∑ α : Fin 4, pderivE4 α τ y * v₀ α := by
        have herr := hdτ_vec_lip y hy_B0 v₀
        have herr_ub : L_dτ * ‖y - p₀‖ * ‖v₀‖ ≤ (1 / 8) * h_base := by
          calc L_dτ * ‖y - p₀‖ * ‖v₀‖
              ≤ L_dτ * (K_rad * h_base) * (K_rad * h_base) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hy_norm hL_dτ_nn) hv₀_norm
                  (norm_nonneg _) (by positivity)
            _ = (L_dτ * K_rad ^ 2 * h_base) * h_base := by ring
            _ ≤ (1 / 8) * h_base := mul_le_mul_of_nonneg_right hh_L1 (le_of_lt hh_base_pos)
        have hsp : (∑ α : Fin 4, pderivE4 α τ y * v₀ α) =
            (∑ α : Fin 4, pderivE4 α τ p₀ * v₀ α) +
            (∑ α : Fin 4, (pderivE4 α τ y - pderivE4 α τ p₀) * v₀ α) := by
          simp only [Fin.sum_univ_four]; ring
        have hlow := (abs_le.mp (le_trans herr herr_ub)).1
        linarith
      have hdτ_y_v : (11 / 16) * h_base ≤ ∑ α : Fin 4, pderivE4 α τ y * v α := by
        have hsp : (∑ α : Fin 4, pderivE4 α τ y * v α) =
            (∑ α : Fin 4, pderivE4 α τ y * v₀ α) +
            (∑ α : Fin 4, pderivE4 α τ y * w_q α) := by
          rw [hv_eq]; simp only [PiLp.add_apply, Fin.sum_univ_four]; ring
        have hw_err : |∑ α : Fin 4, pderivE4 α τ y * w_q α| ≤ (1 / 16) * h_base := by
          refine le_trans (hdτ_vec_pert y hy_B0 w_q) ?_
          have h1 : δ_q ≤ h_base / (16 * M_dτ) :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          have hm := (le_div_iff₀ (by positivity : 0 < 16 * M_dτ)).mp (le_trans hw_q_norm h1)
          linarith
        linarith [(abs_le.mp hw_err).1]
      have hgy_v0 :
          dotProduct (fun α => v₀ α) ((g4 y).mulVec (fun α => v₀ α)) ≤
          (7 / 16) * ε₁ ^ 2 * h_base ^ 2 := by
        have herr := hg_quad_lip y hy_B0 v₀
        have herr_ub : C_g * ‖y - p₀‖ * ‖v₀‖ ^ 2 ≤ (1 / 16) * ε₁ ^ 2 * h_base ^ 2 := by
          calc C_g * ‖y - p₀‖ * ‖v₀‖ ^ 2
              ≤ C_g * (K_rad * h_base) * (K_rad * h_base) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hy_norm hC_g_nn)
                  (pow_le_pow_left₀ (norm_nonneg _) hv₀_norm 2) (sq_nonneg _) (by positivity)
            _ = (C_g * K_rad ^ 3 * h_base) * h_base ^ 2 := by ring
            _ ≤ (ε₁ ^ 2 / 16) * h_base ^ 2 := mul_le_mul_of_nonneg_right hh_Cg (sq_nonneg _)
            _ = (1 / 16) * ε₁ ^ 2 * h_base ^ 2 := by ring
        linarith [le_abs_self (dotProduct (fun α => v₀ α) ((g4 y).mulVec (fun α => v₀ α)) -
          dotProduct (fun α => v₀ α) ((g4 p₀).mulVec (fun α => v₀ α))), herr, herr_ub, hv₀_g0_ub]
      have hgy_v :
          dotProduct (fun α => v α) ((g4 y).mulVec (fun α => v α)) ≤
          (15 / 32) * ε₁ ^ 2 * h_base ^ 2 := by
        have herr := hg_vec_pert y hy_B0 v v₀
        have hv_sub : v - v₀ = w_q := by rw [hv_eq]; abel
        rw [hv_sub] at herr
        have herr_ub : M_g4 * (‖v‖ + ‖v₀‖) * ‖w_q‖ ≤ (1 / 32) * ε₁ ^ 2 * h_base ^ 2 := by
          have hsum_n : ‖v‖ + ‖v₀‖ ≤ 3 * K_rad * h_base := by linarith
          have hδ_bd : δ_q ≤ (ε₁ ^ 2 * h_base) / (96 * M_g4 * K_rad) :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
          have hm := (le_div_iff₀ (by positivity : 0 < 96 * M_g4 * K_rad)).mp
            (le_trans hw_q_norm hδ_bd)
          calc M_g4 * (‖v‖ + ‖v₀‖) * ‖w_q‖
              ≤ M_g4 * (3 * K_rad * h_base) * ‖w_q‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsum_n (le_of_lt hM_g4_pos)) (norm_nonneg _)
            _ = (3 * M_g4 * K_rad * ‖w_q‖) * h_base := by ring
            _ ≤ ((1 / 32) * ε₁ ^ 2 * h_base) * h_base :=
                mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hh_base_pos)
            _ = (1 / 32) * ε₁ ^ 2 * h_base ^ 2 := by ring
        linarith [le_abs_self (dotProduct (fun α => v α) ((g4 y).mulVec (fun α => v α)) -
          dotProduct (fun α => v₀ α) ((g4 y).mulVec (fun α => v₀ α))), herr, herr_ub, hgy_v0]
      refine ⟨hdτ_y_v, ?_⟩
      have hsq_lb : ((11 / 16) * h_base) ^ 2 ≤ (∑ α : Fin 4, pderivE4 α τ y * v α) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdτ_y_v 2
      calc dotProduct (fun α => v α) ((g4 y).mulVec (fun α => v α))
          ≤ (15 / 32) * ε₁ ^ 2 * h_base ^ 2 := hgy_v
        _ ≤ (121 / 256) * ε₁ ^ 2 * h_base ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (sq_nonneg _)
        _ = ε₁ ^ 2 * ((11 / 16) * h_base) ^ 2 := by ring
        _ ≤ ε₁ ^ 2 * (∑ α : Fin 4, pderivE4 α τ y * v α) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_lb (sq_nonneg _)
    obtain ⟨hγ₁_cd, hγ₁_U, hγ₁0, hγ₁1, hγ₁_fut, hγ₁_wide⟩ :=
      straightChord_wide_and_mem_ball4 hU hτ_cd hball_U
        (show K_rad * h_base ≤ r_ball by linarith [hh_le_r, hr_ball_pos])
        hz_Krad hq₁_Krad
        (fun y hy => le_trans (by positivity) (hchord_checks y hy).1)
        (fun y hy => (hchord_checks y hy).2)
    have hz_Ω : z ∈ Ω :=
      hΩ_concat z q₁ _ (hball_U hz_2r) (by rw [hz_τ]; exact le_of_lt hτ_base_pos)
        hq₁_S.1 hγ₁_cd hγ₁_U hγ₁0 hγ₁1 hγ₁_fut hγ₁_wide
    exact riemannCov4_eq_zero_of_riemann4_eq_zero
      (hmin_R z hz_Ω (by rw [hz_τ]; exact hτ_base_lt))
  obtain ⟨ρ, σ, α, β, hne⟩ := hq₁_S.2
  exact hne (hR_q₁_zero ρ σ α β)

theorem riemann4_eq_zero_future_of_zero_on_slice
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {SigmaSlice : Set SpacetimePt4}
    (hzero_set : {q ∈ U | τ q = 0} = SigmaSlice)
    (hcauchy : IsCauchyHypersurface4 g4 U
      (fun p μ => - ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) SigmaSlice)
    (hcompact_diamond : ∀ p_s ∈ U,
      ∃ K : Set SpacetimePt4, IsCompact K ∧ K ⊆ U ∧
        ∀ (γ : ℝ → SpacetimePt4) (a b : ℝ), a ≤ b →
          ContDiffOn ℝ 1 γ (Icc a b) →
          MapsTo γ (Icc a b) U →
          ((γ a ∈ SigmaSlice ∧ γ b = p_s) ∨ (γ a = p_s ∧ γ b ∈ SigmaSlice)) →
          (∀ s ∈ Icc a b,
            0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc a b) s) →
          (∀ s ∈ Icc a b,
            dotProduct (fun α => derivWithin (fun r => γ r α) (Icc a b) s)
              ((g4 (γ s)).mulVec (fun α => derivWithin (fun r => γ r α) (Icc a b) s)) ≤ 0) →
          ∀ s ∈ Icc a b, γ s ∈ K)
    (hR_slice : ∀ p ∈ SigmaSlice, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0)
    {p_star : SpacetimePt4} (hp_star : p_star ∈ U) (hτ_nn : 0 ≤ τ p_star) :
    ∀ ρ σ α β : Fin 4, riemann4 g4 p_star ρ σ α β = 0 := by
  rcases eq_or_lt_of_le hτ_nn with hτ_eq0 | hτ_pos
  · have hmem : p_star ∈ SigmaSlice := by rw [← hzero_set]; exact ⟨hp_star, hτ_eq0.symm⟩
    exact hR_slice p_star hmem
  · have hlor := hvac.lorentzian
    obtain ⟨K_fat, ε₀, hK_fat_cpt, hK_fat_U, hε₀_pos, hK_fat_prop⟩ :=
      exists_widened_past_diamond_compact4 hU hg4 hlor hτ_cd htimelike hzero_set hcauchy
        hcompact_diamond hp_star hτ_pos
    let ε₁ : ℝ := ε₀ / 2
    have hε₁_pos : 0 < ε₁ := half_pos hε₀_pos
    have hε₁_le : ε₁ ≤ ε₀ := half_le_self (le_of_lt hε₀_pos)
    let Ω : Set SpacetimePt4 :=
      {q ∈ U | 0 ≤ τ q ∧ ∃ γ : ℝ → SpacetimePt4,
        ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) ∧
        MapsTo γ (Icc (0 : ℝ) 1) U ∧
        γ 0 = q ∧ γ 1 = p_star ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s) ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          dotProduct (fun α => derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s)
            ((g4 (γ s)).mulVec (fun α => derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s)) ≤
          ε₁ ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc (0 : ℝ) 1) s) ^ 2)}
    have hp_star_Ω : p_star ∈ Ω := by
      refine ⟨hp_star, le_of_lt hτ_pos, fun _ => p_star, contDiffOn_const,
        fun _ _ => hp_star, rfl, rfl, fun s _ => ?_, fun s _ => ?_⟩
      · simp
      · simp
    have hΩ_sub_K : Ω ⊆ K_fat := by
      rintro q ⟨_, hτq, γ, hγ_cd, hγ_U, hγ0, hγ1, hγ_fut, hγ_wide⟩
      have hm := hK_fat_prop γ hγ_cd hγ_U (by rwa [hγ0]) hγ1 hγ_fut
        (fun s hs => le_trans (hγ_wide s hs)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hε₁_pos) hε₁_le 2) (sq_nonneg _)))
        0 ⟨le_rfl, zero_le_one⟩
      rwa [hγ0] at hm
    have hΩ_concat : ∀ (z q₁ : SpacetimePt4) (γ₁ : ℝ → SpacetimePt4),
        z ∈ U → 0 ≤ τ z → q₁ ∈ Ω →
        ContDiffOn ℝ 1 γ₁ (Icc (0 : ℝ) 1) →
        MapsTo γ₁ (Icc (0 : ℝ) 1) U →
        γ₁ 0 = z → γ₁ 1 = q₁ →
        (∀ u ∈ Icc (0 : ℝ) 1,
          0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ₁ u) * derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u) →
        (∀ u ∈ Icc (0 : ℝ) 1,
          dotProduct (fun α => derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u)
            ((g4 (γ₁ u)).mulVec (fun α => derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u)) ≤
          ε₁ ^ 2 * (∑ α : Fin 4, pderivE4 α τ (γ₁ u) * derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) u) ^ 2) →
        z ∈ Ω := by
      rintro z q₁ γ₁ hz_U hτz ⟨_, _, γ₂, hγ₂_cd, hγ₂_U, hγ₂0, hγ₂1, hγ₂_fut, hγ₂_wide⟩
        hγ₁_cd hγ₁_U hγ₁0 hγ₁1 hγ₁_fut hγ₁_wide
      obtain ⟨hΓ0, _, hΓ1, hΓ_cd, hΓ_U, hΓ_fut, hΓ_wide⟩ :=
        smoothConcatCurves4_props (g4 := g4) (U := U) (τ := τ) (q₀ := q₁) (ε := ε₁)
          hγ₁_cd hγ₂_cd hγ₁_U hγ₂_U hγ₁1 hγ₂0 hγ₁_fut hγ₂_fut hγ₁_wide hγ₂_wide
      exact ⟨hz_U, hτz, smoothConcatCurves4 γ₁ γ₂ q₁, hΓ_cd, hΓ_U,
        hΓ0.trans hγ₁0, hΓ1.trans hγ₂1, hΓ_fut, hΓ_wide⟩
    let S_raw : Set SpacetimePt4 := {q ∈ Ω | ∃ ρ σ α β : Fin 4, riemann4 g4 q ρ σ α β ≠ 0}
    let S_bad : Set SpacetimePt4 := closure S_raw
    have hS_bad_sub_K : S_bad ⊆ K_fat :=
      closure_minimal (subset_trans (fun _ hq => hq.1) hΩ_sub_K) hK_fat_cpt.isClosed
    have hS_bad_cpt : IsCompact S_bad := hK_fat_cpt.of_isClosed_subset isClosed_closure hS_bad_sub_K
    have hS_bad_U : S_bad ⊆ U := subset_trans hS_bad_sub_K hK_fat_U
    by_contra hnot_zero
    simp only [not_forall] at hnot_zero
    have hp_star_bad : p_star ∈ S_bad := subset_closure ⟨hp_star_Ω, hnot_zero⟩
    obtain ⟨p₀, hp₀_bad, hp₀_min⟩ :=
      hS_bad_cpt.exists_isMinOn ⟨p_star, hp_star_bad⟩ (hτ_cd.continuousOn.mono hS_bad_U)
    have hp₀_U : p₀ ∈ U := hS_bad_U hp₀_bad
    have hτ_p₀_nn : 0 ≤ τ p₀ := by
      by_contra hlt
      have hneg : τ p₀ < 0 := lt_of_not_ge hlt
      have hnhds : τ ⁻¹' Iio 0 ∈ nhds p₀ :=
        (hτ_cd.continuousOn.continuousAt (hU.mem_nhds hp₀_U)).eventually (Iio_mem_nhds hneg)
      obtain ⟨z, hz_neg, hz_raw⟩ := (mem_closure_iff_nhds.mp hp₀_bad) _ hnhds
      exact not_lt_of_ge hz_raw.1.2.1 hz_neg
    have hmin_R : ∀ z ∈ Ω, τ z < τ p₀ → ∀ ρ σ α β : Fin 4, riemann4 g4 z ρ σ α β = 0 := by
      intro z hz_Ω hτz ρ σ α β
      by_contra hne
      have hz_bad : z ∈ S_bad := subset_closure ⟨hz_Ω, ρ, σ, α, β, hne⟩
      exact not_le_of_gt hτz (hp₀_min hz_bad)
    rcases eq_or_lt_of_le hτ_p₀_nn with hτ_p₀_eq0 | hτ_p₀_pos
    · -- Case `τ p₀ = 0`: apply local Carleman cap at `τ_base = 0` directly off `SigmaSlice`
      obtain ⟨r_ball, c_M, hr_ball_pos, hc_M_pos, hball_U, hcoerc, hcap⟩ :=
        exists_capHeight4_ball hU hg4 hlor hτ_cd htimelike hp₀_U (c_0 := 1) zero_lt_one
      let η : ℝ := (Real.sqrt c_M / 4) * r_ball
      have hη_pos : 0 < η := mul_pos (div_pos (Real.sqrt_pos.mpr hc_M_pos) (by norm_num)) hr_ball_pos
      obtain ⟨hH_cd, hH_p₀, hH_caus⟩ := hcap η hη_pos
      let H_fn := capHeight4 g4 τ p₀ 1 η
      let α_s := capSlope4 g4 τ p₀ 1
      have hα_s_pos : 0 < α_s := div_pos (observerU4_identities hlor htimelike hp₀_U).1 (by positivity)
      have hO_nhds : Metric.ball p₀ r_ball ∩ (H_fn ⁻¹' Ioi 0) ∈ nhds p₀ :=
        Filter.inter_mem (Metric.ball_mem_nhds p₀ hr_ball_pos)
          ((hH_cd.continuousOn.continuousAt (hU.mem_nhds hp₀_U)).eventually
            (Ioi_mem_nhds (by rw [hH_p₀]; exact mul_pos hα_s_pos hη_pos)))
      obtain ⟨q_test, ⟨hq_ball, hq_H⟩, hq_raw⟩ := (mem_closure_iff_nhds.mp hp₀_bad) _ hO_nhds
      have hq_τ_nn : 0 ≤ τ q_test := hq_raw.1.2.1
      have hq_τ_pos : 0 < τ q_test := by
        refine lt_of_le_of_ne hq_τ_nn ?_
        intro h0
        have hslice : q_test ∈ SigmaSlice := by rw [← hzero_set]; exact ⟨hq_raw.1.1, h0.symm⟩
        obtain ⟨ρ, σ, α, β, hne⟩ := hq_raw.2
        exact hne (hR_slice q_test hslice ρ σ α β)
      have hR_zero := riemann4_eq_zero_local_cap hU hg4 hvac (hτ_cd.of_le (by decide)) htimelike
        hr_ball_pos hball_U (τ_base := 0) hH_cd
        (fun q _ hτq hHq => by
          dsimp only [H_fn, capHeight4, α_s] at hHq
          rw [← hτ_p₀_eq0, sub_zero] at hHq
          have h1 : α_s * Real.sqrt (c_M * ‖q - p₀‖ ^ 2) ≤ 2 * α_s * η := by
            have hle := Real.sqrt_le_sqrt
              (show c_M * ‖q - p₀‖ ^ 2 ≤ η ^ 2 +
                dotProduct (fun α => (q - p₀) α) ((capMatrix4 g4 τ p₀ 1).mulVec (fun α => (q - p₀) α))
               from by linarith [hcoerc (q - p₀), sq_pos_of_pos hη_pos])
            calc α_s * Real.sqrt (c_M * ‖q - p₀‖ ^ 2)
                ≤ α_s * Real.sqrt (η ^ 2 + _) := mul_le_mul_of_nonneg_left hle (le_of_lt hα_s_pos)
              _ ≤ 2 * α_s * η := by change 0 ≤ 2 * α_s * η - τ q - _ at hHq; linarith
          rw [Real.sqrt_mul (le_of_lt hc_M_pos), Real.sqrt_sq (norm_nonneg _)] at h1
          have h2 : Real.sqrt c_M * ‖q - p₀‖ ≤ 2 * η := by
            have hm : α_s * (Real.sqrt c_M * ‖q - p₀‖) ≤ α_s * (2 * η) := by linarith
            exact le_of_mul_le_mul_left hm hα_s_pos
          have h3 : ‖q - p₀‖ ≤ r_ball / 2 := by
            have hsqrt_pos : 0 < Real.sqrt c_M := Real.sqrt_pos.mpr hc_M_pos
            have heq : 2 * η = Real.sqrt c_M * (r_ball / 2) := by dsimp [η]; ring
            rw [heq] at h2
            exact le_of_mul_le_mul_left h2 hsqrt_pos
          rw [Metric.mem_ball, dist_eq_norm]
          linarith [hr_ball_pos])
        (fun q hq _ _ => hH_caus q hq)
        ⟨1, zero_lt_one, fun z hz_2r hz_τ _ =>
          riemannCov4_eq_zero_of_riemann4_eq_zero
            (hR_slice z (by rw [← hzero_set]; exact ⟨hball_U hz_2r, hz_τ⟩))⟩
        hq_ball hq_τ_pos hq_H
      obtain ⟨ρ, σ, α, β, hne⟩ := hq_raw.2
      exact hne (hR_zero ρ σ α β)
    · exact riemann4_future_step_pos_tau4 hU hg4 hvac hτ_cd htimelike hε₁_pos hΩ_concat
        hp₀_U hτ_p₀_pos hp₀_bad hmin_R

theorem riemann4_eq_zero_of_globallyHyperbolicVacuum
    {g0 k0 : Sym2Field3}
    (hg0_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk0_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hg0_riem : IsRiemannianMetric3 g0 Set.univ)
    {ιM : Vec3 → SpacetimePt4} {nM : Vec3 → Fin 4 → ℝ}
    (hindM : InducesCauchyData4 minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) ιM nM g0 k0)
    {U : Set SpacetimePt4} {g4 : Sym2Field4} {τ : SpacetimePt4 → ℝ}
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0) :
    ∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0 := by
  have hR_slice : ∀ q ∈ Set.range ι, ∀ ρ σ α β : Fin 4, riemann4 g4 q ρ σ α β = 0 := by
    rintro q ⟨x, rfl⟩ ρ σ α β
    exact riemann4_eq_zero_on_slice hg0_smooth hk0_smooth hg0_riem hindM
      hdev.isOpen_U hdev.contDiff_g4 hdev.vacuum hdev.induces_initial_data x ρ σ α β
  intro p hp
  by_cases hτ_nn : 0 ≤ τ p
  · exact riemann4_eq_zero_future_of_zero_on_slice
      hdev.isOpen_U hdev.contDiff_g4 hdev.vacuum hdev.contDiff_τ hdev.timelike_dτ
      hdev.zero_set_τ hdev.cauchy_slice hdev.compact_causal_between_slice hR_slice hp hτ_nn
  · -- Time reversal `τ' = -τ` for `τ p < 0`
    let τ' : SpacetimePt4 → ℝ := fun q => - τ q
    have hτ'_cd : ContDiffOn ℝ 3 τ' U := hdev.contDiff_τ.neg
    have hpderiv_neg : ∀ q ∈ U, ∀ α : Fin 4, pderivE4 α τ' q = - pderivE4 α τ q := by
      intro q hq α
      have hd : DifferentiableAt ℝ τ q :=
        differentiableAt_of_contDiffOn hdev.isOpen_U (by decide) hdev.contDiff_τ hq
      change fderiv ℝ (fun z => - τ z) q (basisE4 α) = - (fderiv ℝ τ q (basisE4 α))
      rw [hd.hasFDerivAt.fun_neg.fderiv]
      simp
    have htimelike' : ∀ q ∈ U,
        ∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * pderivE4 α τ' q * pderivE4 β τ' q < 0 := by
      intro q hq
      have h1 : (∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * pderivE4 α τ' q * pderivE4 β τ' q) =
          ∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * pderivE4 α τ q * pderivE4 β τ q := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hpderiv_neg q hq α, hpderiv_neg q hq β]; ring
      rw [h1]
      exact hdev.timelike_dτ q hq
    have hzero_set' : {q ∈ U | τ' q = 0} = Set.range ι := by
      have h1 : {q ∈ U | τ' q = 0} = {q ∈ U | τ q = 0} := by
        ext q; simp [τ']
      rw [h1, hdev.zero_set_τ]
    have hcauchy' : IsCauchyHypersurface4 g4 U
        (fun q μ => - ∑ ν : Fin 4, (g4 q)⁻¹ μ ν * pderivE4 ν τ' q) (Set.range ι) := by
      refine ⟨hdev.cauchy_slice.1, fun γ hγ => ?_⟩
      let γ_rev : ℝ → SpacetimePt4 := fun s => γ (- s)
      have hderiv_rev : ∀ s : ℝ, ∀ α : Fin 4,
          deriv (fun r => γ_rev r α) s = - deriv (fun r => γ r α) (- s) := by
        intro s α
        have hγc : ContDiff ℝ 1 (fun r => γ r α) :=
          ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hγ.contDiff
        have hd1 : HasDerivAt (fun r => γ r α) (deriv (fun r => γ r α) (- s)) (- s) :=
          (hγc.differentiable one_ne_zero (- s)).hasDerivAt
        have hd2 : HasDerivAt (fun r : ℝ => - r) (- 1) s :=
          (hasDerivAt_id s).neg
        exact ((hd1.comp s hd2).congr_deriv (by ring)).deriv
      have hγ_rev_inext : IsInextendibleCausalCurve4 g4 U
          (fun q μ => - ∑ ν : Fin 4, (g4 q)⁻¹ μ ν * pderivE4 ν τ q) γ_rev := by
        refine ⟨fun s => hγ.mapsTo (- s),
          hγ.contDiff.comp contDiff_id.neg,
          fun s => ?_, fun s => ?_, ?_, ?_⟩
        · simp_rw [hderiv_rev s]
          have hT_neg : ∀ μ : Fin 4,
              (- ∑ ν : Fin 4, (g4 (γ (- s)))⁻¹ μ ν * pderivE4 ν τ (γ (- s))) =
              - (- ∑ ν : Fin 4, (g4 (γ (- s)))⁻¹ μ ν * pderivE4 ν τ' (γ (- s))) := by
            intro μ
            have hqU := hγ.mapsTo (- s)
            simp_rw [hpderiv_neg (γ (- s)) hqU]
            simp only [Fin.sum_univ_four]; ring
          have hprod :
              dotProduct (fun α => - deriv (fun r => γ r α) (- s))
                ((g4 (γ_rev s)).mulVec (fun μ => - ∑ ν : Fin 4, (g4 (γ_rev s))⁻¹ μ ν * pderivE4 ν τ (γ_rev s))) =
              dotProduct (fun α => deriv (fun r => γ r α) (- s))
                ((g4 (γ (- s))).mulVec (fun μ => - ∑ ν : Fin 4, (g4 (γ (- s)))⁻¹ μ ν * pderivE4 ν τ' (γ (- s)))) := by
            dsimp [γ_rev]
            simp_rw [hT_neg]
            dsimp [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
          rw [hprod]
          exact hγ.future_directed (- s)
        · simp_rw [hderiv_rev s]
          have hprod :
              dotProduct (fun α => - deriv (fun r => γ r α) (- s))
                ((g4 (γ_rev s)).mulVec (fun α => - deriv (fun r => γ r α) (- s))) =
              dotProduct (fun α => deriv (fun r => γ r α) (- s))
                ((g4 (γ (- s))).mulVec (fun α => deriv (fun r => γ r α) (- s))) := by
            dsimp [γ_rev, dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
          rw [hprod]
          exact hγ.causal (- s)
        · rintro ⟨q, hqU, htend⟩
          exact hγ.past_inextendible ⟨q, hqU, by
            have hcomp := htend.comp tendsto_neg_atBot_atTop
            exact hcomp.congr fun s => by simp [γ_rev]⟩
        · rintro ⟨q, hqU, htend⟩
          exact hγ.future_inextendible ⟨q, hqU, by
            have hcomp := htend.comp tendsto_neg_atTop_atBot
            exact hcomp.congr fun s => by simp [γ_rev]⟩
      obtain ⟨s₀, hs₀_mem, hs₀_uniq⟩ := hdev.cauchy_slice.2 γ_rev hγ_rev_inext
      refine ⟨- s₀, hs₀_mem, fun s₁ hs₁ => ?_⟩
      have heq := hs₀_uniq (- s₁) (by dsimp [γ_rev]; simpa using hs₁)
      linarith
    have hcompact' : ∀ p_s ∈ U,
        ∃ K : Set SpacetimePt4, IsCompact K ∧ K ⊆ U ∧
          ∀ (γ : ℝ → SpacetimePt4) (a b : ℝ), a ≤ b →
            ContDiffOn ℝ 1 γ (Icc a b) →
            MapsTo γ (Icc a b) U →
            ((γ a ∈ Set.range ι ∧ γ b = p_s) ∨ (γ a = p_s ∧ γ b ∈ Set.range ι)) →
            (∀ s ∈ Icc a b,
              0 ≤ ∑ α : Fin 4, pderivE4 α τ' (γ s) * derivWithin (fun r => γ r α) (Icc a b) s) →
            (∀ s ∈ Icc a b,
              dotProduct (fun α => derivWithin (fun r => γ r α) (Icc a b) s)
                ((g4 (γ s)).mulVec (fun α => derivWithin (fun r => γ r α) (Icc a b) s)) ≤ 0) →
            ∀ s ∈ Icc a b, γ s ∈ K := by
      intro p_s hp_s
      obtain ⟨K, hK_cpt, hK_U, hK_prop⟩ := hdev.compact_causal_between_slice p_s hp_s
      refine ⟨K, hK_cpt, hK_U, fun γ a b hab hγ_cd hγ_U hends hγ_fut hγ_caus s hs => ?_⟩
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · have hse : s = a := le_antisymm hs.2 hs.1
        rw [hse]
        have hconst : ContDiffOn ℝ 1 (fun _ : ℝ => γ a) (Icc (0 : ℝ) 1) := contDiffOn_const
        rcases hends with ⟨ha_sl, hb_ps⟩ | ⟨ha_ps, hb_sl⟩
        · exact hK_prop (fun _ => γ a) 0 1 zero_le_one hconst (fun _ _ => hγ_U ⟨le_rfl, le_rfl⟩)
            (Or.inl ⟨ha_sl, hb_ps⟩)
            (fun _ _ => by simp)
            (fun _ _ => by simp) 0 ⟨le_rfl, zero_le_one⟩
        · exact hK_prop (fun _ => γ a) 0 1 zero_le_one hconst (fun _ _ => hγ_U ⟨le_rfl, le_rfl⟩)
            (Or.inr ⟨ha_ps, hb_sl⟩)
            (fun _ _ => by simp)
            (fun _ _ => by simp) 0 ⟨le_rfl, zero_le_one⟩
      · let γ_rev : ℝ → SpacetimePt4 := fun r => γ (a + b - r)
        have hmap_rev : MapsTo (fun r : ℝ => a + b - r) (Icc a b) (Icc a b) :=
          fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have hlin_cd : ContDiff ℝ 1 (fun r : ℝ => a + b - r) := contDiff_const.sub contDiff_id
        have hγ_rev_cd : ContDiffOn ℝ 1 γ_rev (Icc a b) :=
          hγ_cd.comp hlin_cd.contDiffOn hmap_rev
        have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab_lt
        have hderiv_rev : ∀ r ∈ Icc a b, ∀ α : Fin 4,
            derivWithin (fun u => γ_rev u α) (Icc a b) r =
              - derivWithin (fun u => γ u α) (Icc a b) (a + b - r) := by
          intro r hr α
          have hγc : ContDiffOn ℝ 1 (fun u => γ u α) (Icc a b) :=
            ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hγ_cd
          have hd1 : HasDerivWithinAt (fun u => γ u α)
              (derivWithin (fun u => γ u α) (Icc a b) (a + b - r)) (Icc a b) (a + b - r) :=
            (hγc.differentiableOn one_ne_zero _ (hmap_rev hr)).hasDerivWithinAt
          have hd2 : HasDerivWithinAt (fun u : ℝ => a + b - u) (- 1) (Icc a b) r :=
            ((hasDerivWithinAt_const r (Icc a b) (a + b)).fun_sub
              (hasDerivWithinAt_id r (Icc a b))).congr_deriv (by ring)
          exact ((hd1.comp r hd2 hmap_rev).congr_deriv (by ring)).derivWithin (hud r hr)
        have hends_rev : (γ_rev a ∈ Set.range ι ∧ γ_rev b = p_s) ∨
            (γ_rev a = p_s ∧ γ_rev b ∈ Set.range ι) := by
          dsimp [γ_rev]
          rw [show a + b - a = b by ring, show a + b - b = a by ring]
          rcases hends with ⟨ha_sl, hb_ps⟩ | ⟨ha_ps, hb_sl⟩
          · exact Or.inr ⟨hb_ps, ha_sl⟩
          · exact Or.inl ⟨hb_sl, ha_ps⟩
        have hm := hK_prop γ_rev a b hab hγ_rev_cd (fun r hr => hγ_U (hmap_rev hr)) hends_rev
          (fun r hr => by
            simp_rw [hderiv_rev r hr]
            have hqU := hγ_U (hmap_rev hr)
            have h1 : (∑ α : Fin 4, pderivE4 α τ (γ_rev r) *
                  (- derivWithin (fun u => γ u α) (Icc a b) (a + b - r))) =
                ∑ α : Fin 4, pderivE4 α τ' (γ (a + b - r)) *
                  derivWithin (fun u => γ u α) (Icc a b) (a + b - r) := by
              dsimp [γ_rev]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [hpderiv_neg _ hqU α]; ring
            rw [h1]
            exact hγ_fut (a + b - r) (hmap_rev hr))
          (fun r hr => by
            simp_rw [hderiv_rev r hr]
            have h1 :
                dotProduct (fun α => - derivWithin (fun u => γ u α) (Icc a b) (a + b - r))
                  ((g4 (γ_rev r)).mulVec (fun α => - derivWithin (fun u => γ u α) (Icc a b) (a + b - r))) =
                dotProduct (fun α => derivWithin (fun u => γ u α) (Icc a b) (a + b - r))
                  ((g4 (γ (a + b - r))).mulVec (fun α => derivWithin (fun u => γ u α) (Icc a b) (a + b - r))) := by
              dsimp [γ_rev, dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
            rw [h1]
            exact hγ_caus (a + b - r) (hmap_rev hr))
          (a + b - s) (hmap_rev hs)
        dsimp [γ_rev] at hm
        rwa [show a + b - (a + b - s) = s by ring] at hm
    exact riemann4_eq_zero_future_of_zero_on_slice
      hdev.isOpen_U hdev.contDiff_g4 hdev.vacuum hτ'_cd htimelike'
      hzero_set' hcauchy' hcompact' hR_slice hp (by dsimp [τ']; linarith)


end TruthMines.LukMoschidisProblem22
end
