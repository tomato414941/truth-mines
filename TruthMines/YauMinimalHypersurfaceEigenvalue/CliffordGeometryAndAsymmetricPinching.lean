import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Coordinate-Exact Embedded Minimal Hypersurfaces in `S^{m+1}` and Clifford Geometry `Σ_{1, m-1}`

Develops the pure-kernel geometric foundation for closed connected embedded `C²` minimal
hypersurfaces `Σ^m = {x ∈ S^{m+1} | Φ(x) = 0} ⊂ ℝ^{m+2}` (`EmbeddedMinimalSphereHypersurface m`)
and constructs the family of Clifford minimal hypersurfaces `Σ_{1, m-1} ⊂ S^{m+1}` across all
dimensions `m ≥ 2`:

1. **Euclidean vector/matrix basics and continuous-function surface functionals**:
   - Standard Euclidean norm/dot product (`vecNormSq`, `vecDot`), Frobenius norm/trace (`matFrobSq`,
     `matTrace`), finite-sum Cauchy-Schwarz (`finset_cauchy_schwarz_sq`), and positive linear
     surface-integral functionals `SurfaceIntegralFunctional Sigma` on compact spaces `Sigma`.
2. **Coordinate-exact `C²` embedded minimal hypersurfaces and compact carrier spaces**:
   - Proves from `hasDerivAt_val` and `grad_continuous` via one-dimensional mean-value segments
     that `Phi.val` is continuous (`TwiceDiffAmbientFunction.continuous_val`), and deduces that
     every `S : EmbeddedMinimalSphereHypersurface m` has a compact carrier space
     `S.carrier = {x : Fin (m + 2) → ℝ // vecNormSq x = 1 ∧ S.Phi.val x = 0}`
     (`EmbeddedMinimalSphereHypersurface.instCompactSpaceCarrier`), together with Takahashi's
     coordinate eigenfunction identity `Δ_Σ x_a + m x_a = 0`.
3. **Concrete Clifford minimal hypersurfaces `Σ_{1, m-1} ⊂ S^{m+1}` for all `m ≥ 2`**:
   - Constructs `cliffordMinimalHypersurface m hm : EmbeddedMinimalSphereHypersurface m` via
     `Φ(x) = ∑_{i < 2} (m - 1) x_i² - ∑_{i ≥ 2} x_i²`, proving path-connectedness (`IsConnected`),
     regularity (`‖∇^S Φ(x)‖² = 4 (m - 1) > 0`), minimality (`H_Σ(x) = 0`), exact constant squared
     second fundamental form `|A(x)|² = m`, sharp asymmetric principal-curvature bounds
     `-√(m - 1) |P u|² ≤ ⟨u, A(x) u⟩ ≤ (1 / √(m - 1)) |P u|²`, and the quadratic eigenfunction
     `q(x) = x_0 x_2` satisfying `Δ_Σ q + 2 m q = 0`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 0: Elementary Euclidean Norms, Cauchy-Schwarz, and Surface Functionals -/

/-- Standard Euclidean norm squared of a vector `v : Fin n → ℝ`. -/
def vecNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- Standard Euclidean inner product of `u v : Fin n → ℝ`. -/
def vecDot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Frobenius norm squared `∑ i, ∑ j, (S i j)²` of a `d × d` real matrix. -/
def matFrobSq {d : ℕ} (S : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (S i j) ^ 2

/-- Trace `∑ i, S i i` of a `d × d` real matrix. -/
def matTrace {d : ℕ} (S : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, S i i

lemma vecNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma matFrobSq_nonneg {d : ℕ} (S : Fin d → Fin d → ℝ) : 0 ≤ matFrobSq S :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Lagrange Cauchy-Schwarz inequality on any `Finset`:
`(∑ i ∈ s, a i * b i)² ≤ (∑ i ∈ s, (a i)²) * (∑ i ∈ s, (b i)²)`. -/
theorem finset_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hid :
      (∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2) =
        2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) -
          (∑ i ∈ s, a i * b i) ^ 2) := by
    have hexp :
        ∀ i j : ι,
          (a i * b j - a j * b i) ^ 2 =
            (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 -
              2 * ((a i * b i) * (a j * b j)) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA :
        (∑ i ∈ s, ∑ j ∈ s, (a i) ^ 2 * (b j) ^ 2) =
          (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    have hB' :
        (∑ i ∈ s, ∑ j ∈ s, (a j) ^ 2 * (b i) ^ 2) =
          (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
    have hC :
        (∑ i ∈ s, ∑ j ∈ s, 2 * ((a i * b i) * (a j * b j))) =
          2 * (∑ i ∈ s, a i * b i) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [sq, ← Finset.sum_mul]
    rw [hA, hB', hC]
    ring
  linarith

lemma vecDot_sq_le_normSq_mul {n : ℕ} (u v : Fin n → ℝ) :
    (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v :=
  finset_cauchy_schwarz_sq Finset.univ u v

/-- Positive linear surface-integral functional on the space `{f : Sigma → ℝ // Continuous f}` of
continuous real-valued functions on a compact topological space `Sigma`. -/
structure SurfaceIntegralFunctional (Sigma : Type*)
    [TopologicalSpace Sigma] [CompactSpace Sigma] where
  int : {f : Sigma → ℝ // Continuous f} → ℝ
  map_add_sub : ∀ f g : {f : Sigma → ℝ // Continuous f},
    int ⟨fun p => f.1 p + g.1 p, f.2.add g.2⟩ = int f + int g
  map_const_mul_sub : ∀ (c : ℝ) (f : {f : Sigma → ℝ // Continuous f}),
    int ⟨fun p => c * f.1 p, continuous_const.mul f.2⟩ = c * int f
  nonneg_of_pointwise_sub : ∀ f : {f : Sigma → ℝ // Continuous f},
    (∀ p : Sigma, 0 ≤ f.1 p) → 0 ≤ int f

namespace SurfaceIntegralFunctional

def eval {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f : Sigma → ℝ) (hf : Continuous f) : ℝ :=
  I.int ⟨f, hf⟩

theorem eval_congr {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) {f g : Sigma → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ p : Sigma, f p = g p) :
    I.eval f hf = I.eval g hg := by
  have hfg : f = g := funext h
  subst hfg
  rfl

theorem map_add {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f g : Sigma → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    {hab : Continuous (fun p => f p + g p)} :
    I.eval (fun p => f p + g p) hab = I.eval f hf + I.eval g hg :=
  I.map_add_sub ⟨f, hf⟩ ⟨g, hg⟩

theorem map_const_mul {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (c : ℝ) (f : Sigma → ℝ) (hf : Continuous f)
    {hcf : Continuous (fun p => c * f p)} :
    I.eval (fun p => c * f p) hcf = c * I.eval f hf :=
  I.map_const_mul_sub c ⟨f, hf⟩

theorem nonneg_of_pointwise {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f : Sigma → ℝ) (hf : Continuous f)
    (h : ∀ p : Sigma, 0 ≤ f p) :
    0 ≤ I.eval f hf :=
  I.nonneg_of_pointwise_sub ⟨f, hf⟩ h

theorem map_zero {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) :
    I.eval (fun _ => (0 : ℝ)) continuous_const = 0 := by
  have h := I.map_const_mul 0 (fun _ => (0 : ℝ)) continuous_const
    (hcf := continuous_const.mul continuous_const)
  have hc : I.eval (fun _ => (0 : ℝ) * 0) (continuous_const.mul continuous_const) =
      I.eval (fun _ => (0 : ℝ)) continuous_const :=
    I.eval_congr _ _ (fun _ => by ring)
  linarith

theorem map_neg {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f : Sigma → ℝ) (hf : Continuous f)
    {hnf : Continuous (fun p => -f p)} :
    I.eval (fun p => -f p) hnf = -I.eval f hf := by
  have h := I.map_const_mul (-1 : ℝ) f hf (hcf := continuous_const.mul hf)
  have hc : I.eval (fun p => (-1 : ℝ) * f p) (continuous_const.mul hf) =
      I.eval (fun p => -f p) hnf :=
    I.eval_congr _ _ (fun _ => by ring)
  linarith

theorem map_sub {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f g : Sigma → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    {hs : Continuous (fun p => f p - g p)} :
    I.eval (fun p => f p - g p) hs = I.eval f hf - I.eval g hg := by
  have hc : I.eval (fun p => f p - g p) hs =
      I.eval (fun p => f p + (-g p)) (hf.add hg.neg) :=
    I.eval_congr _ _ (fun _ => by ring)
  rw [hc, I.map_add f (fun p => -g p) hf hg.neg, I.map_neg g hg]
  ring

theorem mono {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) {f g : Sigma → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ p : Sigma, f p ≤ g p) :
    I.eval f hf ≤ I.eval g hg := by
  have hnn : 0 ≤ I.eval (fun p => g p - f p) (hg.sub hf) :=
    I.nonneg_of_pointwise (fun p => g p - f p) (hg.sub hf)
      (fun p => sub_nonneg.mpr (hfg p))
  rw [I.map_sub g f hg hf] at hnn
  linarith

end SurfaceIntegralFunctional

/-! ## Section 1: Coordinate-Exact `C²` Embedded Minimal Hypersurfaces & Compact Carrier Spaces -/

/-- Twice continuously differentiable ambient real-valued function on `ℝ^d = Fin d → ℝ` specified
by its value, continuous Euclidean gradient, and continuous symmetric Euclidean Hessian via first-
and second-order directional `HasDerivAt` along all affine lines. -/
structure TwiceDiffAmbientFunction (d : ℕ) where
  val : (Fin d → ℝ) → ℝ
  grad : (Fin d → ℝ) → Fin d → ℝ
  hess : (Fin d → ℝ) → Fin d → Fin d → ℝ
  grad_continuous : Continuous grad
  hess_continuous : Continuous hess
  hess_symm : ∀ (x : Fin d → ℝ) (i j : Fin d), hess x i j = hess x j i
  hasDerivAt_val : ∀ (x v : Fin d → ℝ),
    HasDerivAt (fun t : ℝ => val (fun i => x i + t * v i))
      (∑ i : Fin d, grad x i * v i) 0
  hasDerivAt_grad : ∀ (x v : Fin d → ℝ) (i : Fin d),
    HasDerivAt (fun t : ℝ => grad (fun j => x j + t * v j) i)
      (∑ j : Fin d, hess x i j * v j) 0

/-- Directional derivative of `Phi.val` along `s ↦ x + s • v` at any parameter `t : ℝ`. -/
lemma TwiceDiffAmbientFunction.hasDerivAt_line {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Phi.val (fun i => x i + s * v i))
      (∑ i : Fin d, Phi.grad (fun j => x j + t * v j) i * v i) t := by
  let F : ℝ → ℝ := fun u => Phi.val (fun i => (x i + t * v i) + u * v i)
  let G : ℝ → ℝ := fun s => s - t
  have h0 : HasDerivAt F (∑ i : Fin d, Phi.grad (fun i => x i + t * v i) i * v i) (G t) := by
    dsimp [F, G]
    rw [sub_self]
    exact Phi.hasDerivAt_val (fun i => x i + t * v i) v
  have hsub : HasDerivAt G 1 t := (hasDerivAt_id' t).sub_const t
  have hcomp := HasDerivAt.comp t h0 hsub
  have hfun : (F ∘ G) = fun s : ℝ => Phi.val (fun i => x i + s * v i) := by
    funext s; dsimp [F, G, Function.comp]; congr 1; funext i; ring
  rw [hfun, mul_one] at hcomp
  exact hcomp

/-- Mean-value increment identity for `TwiceDiffAmbientFunction`: for every `x y : Fin d → ℝ`,
there exists `c ∈ (0, 1)` such that `Phi.val y - Phi.val x = ∑ i, Phi.grad (x + c (y - x)) i * (y i - x i)`. -/
lemma TwiceDiffAmbientFunction.exists_val_sub_eq_grad_sum {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x y : Fin d → ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      Phi.val y - Phi.val x =
        ∑ i : Fin d, Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i) := by
  let g : ℝ → ℝ := fun s => Phi.val (fun i => x i + s * (y i - x i))
  let g' : ℝ → ℝ := fun s =>
    ∑ i : Fin d, Phi.grad (fun j => x j + s * (y j - x j)) i * (y i - x i)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s :=
    fun s => Phi.hasDerivAt_line x (fun i => y i - x i) s
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun s _ => (hg_deriv s).continuousAt.continuousWithinAt
  have hg_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s :=
    fun s _ => hg_deriv s
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont hg_diff
  refine ⟨c, hc, ?_⟩
  have hg0 : g 0 = Phi.val x := by
    dsimp [g]; congr 1; funext i; ring
  have hg1 : g 1 = Phi.val y := by
    dsimp [g]; congr 1; funext i; ring
  rw [hg0, hg1, sub_zero, div_one] at hslope
  exact hslope.symm

/-- Every `TwiceDiffAmbientFunction` has continuous `val` on `Fin d → ℝ` (proved from
`hasDerivAt_val` and `grad_continuous` via one-dimensional mean-value segments and compactness of
unit cubes). -/
theorem TwiceDiffAmbientFunction.continuous_val {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) : Continuous Phi.val := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro eps heps
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun i => Set.Icc (x i - 1) (x i + 1))
  have hK_comp : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let Gnorm : (Fin d → ℝ) → ℝ := fun z => ∑ i : Fin d, |Phi.grad z i|
  have hG_cont : Continuous Gnorm :=
    continuous_finsetSum Finset.univ (fun i _ => ((continuous_apply i).comp Phi.grad_continuous).abs)
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG_cont.continuousOn
  set B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨min (1 : ℝ) (eps / B), lt_min zero_lt_one (div_pos heps hB_pos), ?_⟩
  intro y hy
  have hy_coord : ∀ i : Fin d, |y i - x i| < min (1 : ℝ) (eps / B) := by
    intro i
    exact lt_of_le_of_lt (dist_le_pi_dist y x i) hy
  obtain ⟨c, hc, hdiff⟩ := Phi.exists_val_sub_eq_grad_sum x y
  have hzc_mem : (fun j => x j + c * (y j - x j)) ∈ K := by
    intro j _
    have hj : |y j - x j| < 1 := lt_of_lt_of_le (hy_coord j) (min_le_left _ _)
    rw [abs_lt] at hj
    have hc0 : 0 < c := hc.1
    have hc1 : c < 1 := hc.2
    constructor <;> nlinarith
  have hG_le : Gnorm (fun j => x j + c * (y j - x j)) ≤ M := by
    have h := hM (fun j => x j + c * (y j - x j)) hzc_mem
    rw [Real.norm_eq_abs] at h
    exact le_trans (le_abs_self _) h
  have hG_le_B : Gnorm (fun j => x j + c * (y j - x j)) < B := by
    have hMB : M ≤ max M 0 := le_max_left _ _
    dsimp [B]
    linarith
  rw [Real.dist_eq, hdiff]
  have hsum_abs :
      |∑ i : Fin d, Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i)| ≤
        (min (1 : ℝ) (eps / B)) * Gnorm (fun j => x j + c * (y j - x j)) := by
    calc
      |∑ i : Fin d, Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i)|
        ≤ ∑ i : Fin d, |Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |Phi.grad (fun j => x j + c * (y j - x j)) i| * |y i - x i| := by
          refine Finset.sum_congr rfl (fun i _ => abs_mul _ _)
      _ ≤ ∑ i : Fin d,
            |Phi.grad (fun j => x j + c * (y j - x j)) i| * min (1 : ℝ) (eps / B) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact mul_le_mul_of_nonneg_left (le_of_lt (hy_coord i)) (abs_nonneg _)
      _ = (min (1 : ℝ) (eps / B)) * Gnorm (fun j => x j + c * (y j - x j)) := by
          dsimp [Gnorm]
          rw [← Finset.sum_mul, mul_comm]
  have hdelta_le : min (1 : ℝ) (eps / B) ≤ eps / B := min_le_right _ _
  have hG_nn : 0 ≤ Gnorm (fun j => x j + c * (y j - x j)) :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc
    |∑ i : Fin d, Phi.grad (fun j => x j + c * (y j - x j)) i * (y i - x i)|
      ≤ (min (1 : ℝ) (eps / B)) * Gnorm (fun j => x j + c * (y j - x j)) := hsum_abs
    _ ≤ (eps / B) * Gnorm (fun j => x j + c * (y j - x j)) :=
        mul_le_mul_of_nonneg_right hdelta_le hG_nn
    _ < (eps / B) * B := mul_lt_mul_of_pos_left hG_le_B (div_pos heps hB_pos)
    _ = eps := div_mul_cancel₀ eps (ne_of_gt hB_pos)

/-- Tangential spherical gradient `(∇^{S} Φ)(x) = ∇Φ(x) - ⟨∇Φ(x), x⟩ x` on `S^{d-1} ⊂ ℝ^d`. -/
def sphereGradientVec {d : ℕ} (Phi : TwiceDiffAmbientFunction d) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  Phi.grad x i - (∑ j : Fin d, Phi.grad x j * x j) * x i

/-- Unit normal vector `n(x) = ∇^{S} Φ(x) / ‖∇^{S} Φ(x)‖` to `{Φ = 0} ⊂ S^{d-1}` in `T_x S^{d-1}`. -/
noncomputable def sphereUnitNormalVec {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  sphereGradientVec Phi x i / Real.sqrt (vecNormSq (sphereGradientVec Phi x))

/-- Orthogonal projector `(P_x)_{ij} = δ_{ij} - x_i x_j - n_i(x) n_j(x)` from `ℝ^d` onto `T_x Σ`. -/
noncomputable def tangentialProjectorEntry {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x : Fin d → ℝ) (i j : Fin d) : ℝ :=
  (if i = j then (1 : ℝ) else 0) -
    x i * x j -
    sphereUnitNormalVec Phi x i * sphereUnitNormalVec Phi x j

/-- Ambient matrix representation `A_{ij}(x)` of the second fundamental form of `{Φ = 0} ⊂ S^{m+1}`
(extended by zero on `span{x, n(x)}`):
`A_{ij}(x) = (-(P_x (D²Φ(x)) P_x)_{ij} + ⟨∇Φ(x), x⟩ (P_x)_{ij}) / ‖∇^{S} Φ(x)‖`. -/
noncomputable def shapeOperatorEntry {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ)
    (i j : Fin (m + 2)) : ℝ :=
  (-(∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
      tangentialProjectorEntry Phi x i k * Phi.hess x k l *
        tangentialProjectorEntry Phi x l j) +
    (∑ k : Fin (m + 2), Phi.grad x k * x k) * tangentialProjectorEntry Phi x i j) /
  Real.sqrt (vecNormSq (sphereGradientVec Phi x))

/-- Squared norm `|A(x)|² = ∑_{i,j} A_{ij}(x)²` of the second fundamental form on `Σ^m ⊂ S^{m+1}`. -/
noncomputable def shapeOperatorFrobSq {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (shapeOperatorEntry Phi x i j) ^ 2

/-- Scaled mean curvature `‖∇^{S} Φ(x)‖ * H_Σ(x)` of `{Φ = 0} ⊂ S^{m+1}`:
`-(tr D²Φ(x) - D²Φ(x)(x, x) - D²Φ(x)(n(x), n(x))) + m ⟨∇Φ(x), x⟩`. -/
noncomputable def scaledMeanCurvatureExpr {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  -((∑ i : Fin (m + 2), Phi.hess x i i) -
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), x i * Phi.hess x i j * x j) -
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        sphereUnitNormalVec Phi x i * Phi.hess x i j * sphereUnitNormalVec Phi x j)) +
    (m : ℝ) * (∑ i : Fin (m + 2), Phi.grad x i * x i)

/-- Intrinsic Laplace-Beltrami operator `(Δ_Σ (f|_Σ))(x)` of an ambient `C²` function `f` restricted
to a minimal hypersurface `Σ^m = {x ∈ S^{m+1} | Φ(x) = 0}` (`H_Σ(x) = 0`):
`(tr D²f(x) - D²f(x)(x, x) - D²f(x)(n(x), n(x))) - m ⟨∇f(x), x⟩`. -/
noncomputable def minimalSurfaceLaplaceBeltrami {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  ((∑ i : Fin (m + 2), f.hess x i i) -
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), x i * f.hess x i j * x j) -
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      sphereUnitNormalVec Phi x i * f.hess x i j * sphereUnitNormalVec Phi x j)) -
  (m : ℝ) * (∑ i : Fin (m + 2), f.grad x i * x i)

/-- Closed connected embedded `C²` minimal hypersurface `Σ^m = {x ∈ S^{m+1} | Φ(x) = 0} ⊂ S^{m+1}`
(compact as a closed subset of the unit sphere `S^{m+1} ⊂ ℝ^{m+2}`, see
`EmbeddedMinimalSphereHypersurface.isCompact_carrierSet`). -/
structure EmbeddedMinimalSphereHypersurface (m : ℕ) where
  Phi : TwiceDiffAmbientFunction (m + 2)
  hDim : 2 ≤ m
  hConnected : IsConnected {x : Fin (m + 2) → ℝ | vecNormSq x = 1 ∧ Phi.val x = 0}
  hRegular : ∀ x : Fin (m + 2) → ℝ,
    vecNormSq x = 1 → Phi.val x = 0 → 0 < vecNormSq (sphereGradientVec Phi x)
  hMinimal : ∀ x : Fin (m + 2) → ℝ,
    vecNormSq x = 1 → Phi.val x = 0 → scaledMeanCurvatureExpr Phi x = 0

/-- Underlying ambient subset `Σ^m = {x ∈ ℝ^{m+2} | ‖x‖² = 1 ∧ Φ(x) = 0}` of `S`. -/
def EmbeddedMinimalSphereHypersurface.carrierSet {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) : Set (Fin (m + 2) → ℝ) :=
  {x : Fin (m + 2) → ℝ | vecNormSq x = 1 ∧ S.Phi.val x = 0}

/-- Underlying topological carrier type `↥S.carrierSet` of `S`. -/
def EmbeddedMinimalSphereHypersurface.carrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) : Type :=
  ↥S.carrierSet

instance {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    TopologicalSpace S.carrier :=
  inferInstanceAs (TopologicalSpace ↥S.carrierSet)

/-- Every `EmbeddedMinimalSphereHypersurface` has a compact carrier set in `ℝ^{m+2}`. -/
theorem EmbeddedMinimalSphereHypersurface.isCompact_carrierSet {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) :
    IsCompact S.carrierSet := by
  let cube : Set (Fin (m + 2) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hcube : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hnorm_cont : Continuous (fun x : Fin (m + 2) → ℝ => vecNormSq x) :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2)
  have hclosed : IsClosed S.carrierSet :=
    (isClosed_eq hnorm_cont continuous_const).inter
      (isClosed_eq S.Phi.continuous_val continuous_const)
  refine hcube.of_isClosed_subset hclosed ?_
  intro x hx i _
  have hxi_sq : (x i) ^ 2 ≤ 1 := by
    have hle : (x i) ^ 2 ≤ vecNormSq x := by
      unfold vecNormSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    linarith [hx.1]
  have habs : |x i| ≤ 1 := by
    have h1 : |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hxi_sq
    nlinarith [abs_nonneg (x i)]
  exact abs_le.mp habs

instance EmbeddedMinimalSphereHypersurface.instCompactSpaceCarrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) :
    CompactSpace S.carrier :=
  isCompact_iff_compactSpace.mp S.isCompact_carrierSet

instance EmbeddedMinimalSphereHypersurface.instNonemptyCarrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) :
    Nonempty S.carrier :=
  S.hConnected.nonempty.to_subtype

/-- Coordinate linear function `x ↦ x_a` on `ℝ^d` as a `TwiceDiffAmbientFunction d`. -/
def ambientCoordFunction {d : ℕ} (a : Fin d) : TwiceDiffAmbientFunction d where
  val := fun x => x a
  grad := fun _ i => if i = a then 1 else 0
  hess := fun _ _ _ => 0
  grad_continuous := continuous_const
  hess_continuous := continuous_const
  hess_symm := fun _ _ _ => rfl
  hasDerivAt_val := fun x v => by
    have hlin : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0 := by
      have hm := (hasDerivAt_id' (0 : ℝ)).mul_const (v a)
      exact ((hasDerivAt_const (0 : ℝ) (x a)).add hm).congr_deriv (by ring)
    have hsum : (∑ i : Fin d, (if i = a then (1 : ℝ) else 0) * v i) = v a := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℝ) else 0) * v i = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        simp [Finset.ne_of_mem_erase hi]
      rw [hoff, add_zero]; simp
    rw [hsum]
    exact hlin
  hasDerivAt_grad := fun _ _ _ => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) _

/-- **Takahashi Coordinate Eigenvalue Verification**:
For any defining function `Phi` and coordinate `a : Fin (m + 2)`, the ambient coordinate function
`f_a(x) = x_a` satisfies `Δ_Σ f_a(x) + m f_a(x) = 0` identically, confirming the exact sign and
normalization `λ = m` of `minimalSurfaceLaplaceBeltrami`. -/
theorem takahashi_coordinate_eigenvalue_identity {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (a : Fin (m + 2)) (x : Fin (m + 2) → ℝ) :
    minimalSurfaceLaplaceBeltrami Phi (ambientCoordFunction a) x +
      (m : ℝ) * (ambientCoordFunction a).val x = 0 := by
  unfold minimalSurfaceLaplaceBeltrami ambientCoordFunction
  dsimp only
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, zero_sub]
  have hsum : (∑ i : Fin (m + 2), (if i = a then (1 : ℝ) else 0) * x i) = x a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hoff : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℝ) else 0) * x i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [Finset.ne_of_mem_erase hi]
    rw [hoff, add_zero]; simp
  rw [hsum]
  ring

/-! ## Section 2: Concrete Clifford Minimal Hypersurfaces `Σ_{1, m-1} ⊂ S^{m+1}` for All `m ≥ 2` -/

/-- Two-valued quadratic weight `(m - 1)` on `{0, 1}` and `-1` on `{2, ..., m + 1}` defining the
Clifford minimal hypersurface `Σ_{1, m-1} = S¹(1 / √m) × S^{m-1}(√((m - 1) / m)) ⊂ S^{m+1}`. -/
def cliffordWeight (m : ℕ) (i : Fin (m + 2)) : ℝ :=
  if i.1 < 2 then ((m : ℝ) - 1) else -1

lemma cliffordWeight_sq_eq (m : ℕ) (i : Fin (m + 2)) :
    (cliffordWeight m i) ^ 2 = ((m : ℝ) - 2) * cliffordWeight m i + ((m : ℝ) - 1) := by
  unfold cliffordWeight
  split_ifs <;> ring

lemma cliffordWeight_cube_eq (m : ℕ) (i : Fin (m + 2)) :
    (cliffordWeight m i) ^ 3 =
      (((m : ℝ) - 2) ^ 2 + ((m : ℝ) - 1)) * cliffordWeight m i +
        ((m : ℝ) - 2) * ((m : ℝ) - 1) := by
  have h2 := cliffordWeight_sq_eq m i
  calc
    (cliffordWeight m i) ^ 3 = (cliffordWeight m i) ^ 2 * cliffordWeight m i := by ring
    _ = (((m : ℝ) - 2) * cliffordWeight m i + ((m : ℝ) - 1)) * cliffordWeight m i := by rw [h2]
    _ = ((m : ℝ) - 2) * (cliffordWeight m i) ^ 2 + ((m : ℝ) - 1) * cliffordWeight m i := by ring
    _ = ((m : ℝ) - 2) * (((m : ℝ) - 2) * cliffordWeight m i + ((m : ℝ) - 1)) +
          ((m : ℝ) - 1) * cliffordWeight m i := by rw [h2]
    _ = (((m : ℝ) - 2) ^ 2 + ((m : ℝ) - 1)) * cliffordWeight m i +
          ((m : ℝ) - 2) * ((m : ℝ) - 1) := by ring

lemma cliffordWeight_sum (m : ℕ) :
    (∑ i : Fin (m + 2), cliffordWeight m i) = (m : ℝ) - 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : cliffordWeight m 0 = (m : ℝ) - 1 := by
    unfold cliffordWeight; simp
  have h1 : cliffordWeight m (Fin.succ 0) = (m : ℝ) - 1 := by
    unfold cliffordWeight; simp
  have htail : (∑ j : Fin m, cliffordWeight m j.succ.succ) = -(m : ℝ) := by
    have hpt : ∀ j : Fin m, cliffordWeight m j.succ.succ = (-1 : ℝ) := by
      intro j
      unfold cliffordWeight
      simp
    simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [h0, h1, htail]
  ring

/-- Quadratic defining function `Φ_m(x) = ∑_{i < 2} (m - 1) x_i² - ∑_{i ≥ 2} x_i²` of the Clifford
minimal hypersurface `Σ_{1, m-1} ⊂ S^{m+1} ⊂ ℝ^{m+2}` as a `TwiceDiffAmbientFunction (m + 2)`. -/
def cliffordDefiningFunction (m : ℕ) : TwiceDiffAmbientFunction (m + 2) where
  val := fun x => ∑ i : Fin (m + 2), cliffordWeight m i * (x i) ^ 2
  grad := fun x i => 2 * cliffordWeight m i * x i
  hess := fun _ i j => if i = j then 2 * cliffordWeight m i else 0
  grad_continuous :=
    continuous_pi (fun i => continuous_const.mul (continuous_apply i))
  hess_continuous := continuous_const
  hess_symm := fun _ i j => by
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  hasDerivAt_val := fun x v => by
    have hterm :
        ∀ i ∈ (Finset.univ : Finset (Fin (m + 2))),
          HasDerivAt (fun t : ℝ => cliffordWeight m i * (x i + t * v i) ^ 2)
            (2 * cliffordWeight m i * x i * v i) 0 := by
      intro i _
      have hlin : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
        have hm := (hasDerivAt_id' (0 : ℝ)).mul_const (v i)
        exact ((hasDerivAt_const (0 : ℝ) (x i)).add hm).congr_deriv (by ring)
      have hsq := (hlin.pow 2).const_mul (cliffordWeight m i)
      exact hsq.congr_deriv (by ring)
    have hs := HasDerivAt.sum hterm
    have hfn :
        (∑ i : Fin (m + 2), fun t : ℝ => cliffordWeight m i * (x i + t * v i) ^ 2) =
          fun t : ℝ => ∑ i : Fin (m + 2), cliffordWeight m i * (x i + t * v i) ^ 2 := by
      funext t; simp
    rw [hfn] at hs
    exact hs
  hasDerivAt_grad := fun x v i => by
    have hlin : HasDerivAt (fun t : ℝ => 2 * cliffordWeight m i * (x i + t * v i))
        (2 * cliffordWeight m i * v i) 0 := by
      have hm := (hasDerivAt_id' (0 : ℝ)).mul_const (v i)
      exact (((hasDerivAt_const (0 : ℝ) (x i)).add hm).const_mul
        (2 * cliffordWeight m i)).congr_deriv (by ring)
    have hsum :
        (∑ j : Fin (m + 2), (if i = j then 2 * cliffordWeight m i else 0) * v j) =
          2 * cliffordWeight m i * v i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff :
          ∑ j ∈ Finset.univ.erase i,
            (if i = j then 2 * cliffordWeight m i else 0) * v j = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hij]
      rw [hoff, add_zero]; simp
    rw [hsum]
    exact hlin

lemma clifford_grad_dot_self (m : ℕ) (x : Fin (m + 2) → ℝ) :
    (∑ i : Fin (m + 2), (cliffordDefiningFunction m).grad x i * x i) =
      2 * (cliffordDefiningFunction m).val x := by
  unfold cliffordDefiningFunction
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma clifford_sphereGradientVec_eq (m : ℕ) {x : Fin (m + 2) → ℝ}
    (hx0 : (cliffordDefiningFunction m).val x = 0) (i : Fin (m + 2)) :
    sphereGradientVec (cliffordDefiningFunction m) x i =
      2 * cliffordWeight m i * x i := by
  unfold sphereGradientVec
  rw [clifford_grad_dot_self, hx0]
  dsimp [cliffordDefiningFunction]
  ring

/-- Exact constant squared spherical gradient `‖∇^{S} Φ_m(x)‖² = 4 (m - 1) > 0` at every point of
the Clifford minimal hypersurface `Σ_{1, m-1} ⊂ S^{m+1}`. -/
theorem clifford_sphereGradient_normSq (m : ℕ) {x : Fin (m + 2) → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : (cliffordDefiningFunction m).val x = 0) :
    vecNormSq (sphereGradientVec (cliffordDefiningFunction m) x) = 4 * ((m : ℝ) - 1) := by
  unfold vecNormSq at hx1 ⊢
  have hpt :
      ∀ i : Fin (m + 2),
        (sphereGradientVec (cliffordDefiningFunction m) x i) ^ 2 =
          4 * ((m : ℝ) - 2) * (cliffordWeight m i * (x i) ^ 2) +
            4 * ((m : ℝ) - 1) * (x i) ^ 2 := by
    intro i
    rw [clifford_sphereGradientVec_eq m hx0 i]
    have h2 := cliffordWeight_sq_eq m i
    calc
      (2 * cliffordWeight m i * x i) ^ 2
        = 4 * (cliffordWeight m i) ^ 2 * (x i) ^ 2 := by ring
      _ = 4 * (((m : ℝ) - 2) * cliffordWeight m i + ((m : ℝ) - 1)) * (x i) ^ 2 := by rw [h2]
      _ = 4 * ((m : ℝ) - 2) * (cliffordWeight m i * (x i) ^ 2) +
            4 * ((m : ℝ) - 1) * (x i) ^ 2 := by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  change 4 * ((m : ℝ) - 2) * (cliffordDefiningFunction m).val x +
      4 * ((m : ℝ) - 1) * (∑ i : Fin (m + 2), (x i) ^ 2) = 4 * ((m : ℝ) - 1)
  rw [hx0, hx1]
  ring

/-- Exact vanishing mean curvature `scaledMeanCurvatureExpr Φ_m x = 0` at every point of
`Σ_{1, m-1} ⊂ S^{m+1}` (`m ≥ 2`). -/
theorem clifford_scaledMeanCurvature_eq_zero {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : (cliffordDefiningFunction m).val x = 0) :
    scaledMeanCurvatureExpr (cliffordDefiningFunction m) x = 0 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hw_sq : vecNormSq (sphereGradientVec (cliffordDefiningFunction m) x) = 4 * ((m : ℝ) - 1) :=
    clifford_sphereGradient_normSq m hx1 hx0
  have hw_pos : 0 < 4 * ((m : ℝ) - 1) := by positivity
  have hsqrt_ne : Real.sqrt (4 * ((m : ℝ) - 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw_pos)
  unfold scaledMeanCurvatureExpr
  rw [clifford_grad_dot_self, hx0, mul_zero, mul_zero, add_zero]
  have htr :
      (∑ i : Fin (m + 2), (cliffordDefiningFunction m).hess x i i) = 2 * ((m : ℝ) - 2) := by
    dsimp [cliffordDefiningFunction]
    simp only [↓reduceIte]
    rw [← Finset.mul_sum, cliffordWeight_sum]
  have hxx :
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        x i * (cliffordDefiningFunction m).hess x i j * x j) = 0 := by
    have hrow :
        ∀ i : Fin (m + 2),
          (∑ j : Fin (m + 2), x i * (cliffordDefiningFunction m).hess x i j * x j) =
            2 * (cliffordWeight m i * (x i) ^ 2) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff :
          ∑ j ∈ Finset.univ.erase i,
            x i * (cliffordDefiningFunction m).hess x i j * x j = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [cliffordDefiningFunction, hij]
      rw [hoff, add_zero]
      dsimp [cliffordDefiningFunction]; simp; ring
    simp_rw [hrow, ← Finset.mul_sum]
    change 2 * (cliffordDefiningFunction m).val x = 0
    rw [hx0, mul_zero]
  have hnunu :
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        sphereUnitNormalVec (cliffordDefiningFunction m) x i *
          (cliffordDefiningFunction m).hess x i j *
          sphereUnitNormalVec (cliffordDefiningFunction m) x j) = 2 * ((m : ℝ) - 2) := by
    have hrow :
        ∀ i : Fin (m + 2),
          (∑ j : Fin (m + 2),
            sphereUnitNormalVec (cliffordDefiningFunction m) x i *
              (cliffordDefiningFunction m).hess x i j *
              sphereUnitNormalVec (cliffordDefiningFunction m) x j) =
            (2 / ((m : ℝ) - 1)) * ((cliffordWeight m i) ^ 3 * (x i) ^ 2) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff :
          ∑ j ∈ Finset.univ.erase i,
            sphereUnitNormalVec (cliffordDefiningFunction m) x i *
              (cliffordDefiningFunction m).hess x i j *
              sphereUnitNormalVec (cliffordDefiningFunction m) x j = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [cliffordDefiningFunction, hij]
      rw [hoff, add_zero]
      unfold sphereUnitNormalVec
      rw [hw_sq, clifford_sphereGradientVec_eq m hx0 i]
      dsimp [cliffordDefiningFunction]
      simp only [↓reduceIte]
      have hsq_rt : (Real.sqrt (4 * ((m : ℝ) - 1))) ^ 2 = 4 * ((m : ℝ) - 1) :=
        Real.sq_sqrt (le_of_lt hw_pos)
      field_simp [hsqrt_ne, ne_of_gt hm1_pos]
      rw [hsq_rt]
      ring
    simp_rw [hrow, ← Finset.mul_sum]
    have hcube_sum :
        (∑ i : Fin (m + 2), (cliffordWeight m i) ^ 3 * (x i) ^ 2) =
          ((m : ℝ) - 2) * ((m : ℝ) - 1) := by
      have hpt :
          ∀ i : Fin (m + 2),
            (cliffordWeight m i) ^ 3 * (x i) ^ 2 =
              (((m : ℝ) - 2) ^ 2 + ((m : ℝ) - 1)) * (cliffordWeight m i * (x i) ^ 2) +
                ((m : ℝ) - 2) * ((m : ℝ) - 1) * (x i) ^ 2 := by
        intro i
        rw [cliffordWeight_cube_eq m i]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold vecNormSq at hx1
      change (((m : ℝ) - 2) ^ 2 + ((m : ℝ) - 1)) * (cliffordDefiningFunction m).val x +
          ((m : ℝ) - 2) * ((m : ℝ) - 1) * (∑ i : Fin (m + 2), (x i) ^ 2) = _
      rw [hx0, hx1]
      ring
    rw [hcube_sum]
    field_simp [ne_of_gt hm1_pos]
  rw [htr, hxx, hnunu]
  ring

/-- Canonical basepoint `(1 / √m, 0, √((m - 1) / m), 0, ..., 0)` on `Σ_{1, m-1} ⊂ S^{m+1}`. -/
noncomputable def cliffordBasepoint (m : ℕ) (i : Fin (m + 2)) : ℝ :=
  if i.1 = 0 then 1 / Real.sqrt (m : ℝ)
  else if i.1 = 2 then Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
  else 0

lemma cliffordBasepoint_mem {m : ℕ} (hm : 2 ≤ m) :
    vecNormSq (cliffordBasepoint m) = 1 ∧
      (cliffordDefiningFunction m).val (cliffordBasepoint m) = 0 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  let i0 : Fin (m + 2) := ⟨0, by omega⟩
  let i2 : Fin (m + 2) := ⟨2, by omega⟩
  have hi02 : i0 ≠ i2 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i0, i2] at hv
    omega
  have hsq0 : (cliffordBasepoint m i0) ^ 2 = 1 / (m : ℝ) := by
    unfold cliffordBasepoint
    dsimp [i0]
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hm_pos)]
  have hsq2 : (cliffordBasepoint m i2) ^ 2 = ((m : ℝ) - 1) / (m : ℝ) := by
    unfold cliffordBasepoint
    dsimp [i2]
    exact Real.sq_sqrt (div_nonneg hm1_nn (le_of_lt hm_pos))
  have hother : ∀ i : Fin (m + 2), i ≠ i0 → i ≠ i2 → cliffordBasepoint m i = 0 := by
    intro i h0 h2
    unfold cliffordBasepoint
    have hv0 : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
    have hv2 : i.1 ≠ 2 := fun h => h2 (Fin.ext h)
    simp [hv0, hv2]
  constructor
  · unfold vecNormSq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hi2_mem : i2 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hi02.symm, Finset.mem_univ i2⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hi2_mem]
    have hoff :
        ∑ i ∈ (Finset.univ.erase i0).erase i2, (cliffordBasepoint m i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi2' : i ≠ i2 := (Finset.mem_erase.mp hi).1
      have hi0' : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hother i hi0' hi2']; ring
    rw [hoff, add_zero, hsq0, hsq2]
    field_simp [ne_of_gt hm_pos]
    ring
  · dsimp [cliffordDefiningFunction]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hi2_mem : i2 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hi02.symm, Finset.mem_univ i2⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hi2_mem]
    have hoff :
        ∑ i ∈ (Finset.univ.erase i0).erase i2,
          cliffordWeight m i * (cliffordBasepoint m i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi2' : i ≠ i2 := (Finset.mem_erase.mp hi).1
      have hi0' : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hother i hi0' hi2']; ring
    rw [hoff, add_zero, hsq0, hsq2]
    have hw0 : cliffordWeight m i0 = (m : ℝ) - 1 := rfl
    have hw2 : cliffordWeight m i2 = -1 := rfl
    rw [hw0, hw2]
    field_simp [ne_of_gt hm_pos]
    ring

/-- Split-factor norm identities on `Σ_{1, m-1}`: `(x_0)² + (x_1)² = 1 / m` and
`∑_{j : Fin m} x_{j + 2}² = (m - 1) / m`. -/
lemma clifford_factor_normSq {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : (cliffordDefiningFunction m).val x = 0) :
    (x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2 = 1 / (m : ℝ) ∧
    (∑ j : Fin m, (x ⟨j.1 + 2, by omega⟩) ^ 2) = ((m : ℝ) - 1) / (m : ℝ) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsplit_any :
      ∀ f : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), f i) =
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ j : Fin m, f ⟨j.1 + 2, by omega⟩ := by
    intro f
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0eq : f 0 = f ⟨0, by omega⟩ := rfl
    have h1eq : f (Fin.succ 0) = f ⟨1, by omega⟩ := by congr 1
    have htail :
        (∑ j : Fin m, f j.succ.succ) = ∑ j : Fin m, f ⟨j.1 + 2, by omega⟩ := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj : j.succ.succ = (⟨j.1 + 2, by omega⟩ : Fin (m + 2)) := by apply Fin.ext; dsimp
      rw [hj]
    rw [h0eq, h1eq, htail]
    ring
  have htotal :
      vecNormSq x =
        ((x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2) +
          ∑ j : Fin m, (x ⟨j.1 + 2, by omega⟩) ^ 2 := by
    unfold vecNormSq
    exact hsplit_any (fun i => (x i) ^ 2)
  have hval_split :
      (cliffordDefiningFunction m).val x =
        ((m : ℝ) - 1) * ((x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2) -
          ∑ j : Fin m, (x ⟨j.1 + 2, by omega⟩) ^ 2 := by
    dsimp [cliffordDefiningFunction]
    rw [hsplit_any (fun i => cliffordWeight m i * (x i) ^ 2)]
    have hw0 : cliffordWeight m ⟨0, by omega⟩ = (m : ℝ) - 1 := rfl
    have hw1 : cliffordWeight m ⟨1, by omega⟩ = (m : ℝ) - 1 := rfl
    have htail :
        (∑ j : Fin m, cliffordWeight m ⟨j.1 + 2, by omega⟩ * (x ⟨j.1 + 2, by omega⟩) ^ 2) =
          -(∑ j : Fin m, (x ⟨j.1 + 2, by omega⟩) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hge : ¬ ((⟨j.1 + 2, by omega⟩ : Fin (m + 2)).1 < 2) := by dsimp; omega
      unfold cliffordWeight
      rw [ite_eq_right_iff.mpr (fun h => absurd h hge)]
      ring
    have h0eq : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
    have h1eq : (1 : Fin (m + 2)) = ⟨1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (show 1 < m + 2 by omega))
    simp only [hw0, hw1, htail, h0eq, h1eq]
    ring
  rw [hx1] at htotal
  rw [hx0] at hval_split
  have hfirst : (x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2 = 1 / (m : ℝ) := by
    have hsum : (m : ℝ) * ((x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2) = 1 := by
      linarith
    field_simp [ne_of_gt hm_pos]
    linarith
  refine ⟨hfirst, ?_⟩
  rw [hfirst] at htotal
  field_simp [ne_of_gt hm_pos] at htotal ⊢
  linarith

/-- Continuous path on the sphere `{u : Fin k → ℝ | ‖u‖² = r²}` (`k ≥ 2`, `r > 0`) from
`r • e_0` (`t = 0`) to any target `u` with `vecNormSq u = r²` (`t = 1`). -/
private noncomputable def sphereArcFromPole {k : ℕ} (_hk : 2 ≤ k) (r : ℝ)
    (u : Fin k → ℝ) (t : ℝ) : Fin k → ℝ :=
  if u = (fun j => if j.1 = 0 then -r else 0) then
    fun j =>
      if j.1 = 0 then r * Real.cos (Real.pi * t)
      else if j.1 = 1 then r * Real.sin (Real.pi * t)
      else 0
  else
    let w : Fin k → ℝ := fun j => (1 - t) * (if j.1 = 0 then r else 0) + t * u j
    fun j => (r / Real.sqrt (vecNormSq w)) * w j

private lemma sphereArcFromPole_props {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    {u : Fin k → ℝ} (hu : vecNormSq u = r ^ 2) :
    ContinuousOn (sphereArcFromPole hk r u) (Set.Icc (0 : ℝ) 1) ∧
    sphereArcFromPole hk r u 0 = (fun j => if j.1 = 0 then r else 0) ∧
    sphereArcFromPole hk r u 1 = u ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, vecNormSq (sphereArcFromPole hk r u t) = r ^ 2 := by
  let e0 : Fin k → ℝ := fun j => if j.1 = 0 then r else 0
  let eneg : Fin k → ℝ := fun j => if j.1 = 0 then -r else 0
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [j0, j1] at hv
    omega
  by_cases hneg : u = eneg
  · have hfn :
        sphereArcFromPole hk r u =
          fun t j =>
            if j.1 = 0 then r * Real.cos (Real.pi * t)
            else if j.1 = 1 then r * Real.sin (Real.pi * t)
            else 0 := by
      funext t j
      unfold sphereArcFromPole
      simp [eneg] at hneg
      simp [hneg]
    rw [hfn]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.mpr (fun j => ?_)
      by_cases h0 : j.1 = 0
      · simp only [h0, ↓reduceIte]
        exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
      · by_cases h1 : j.1 = 1
        · simp only [↓reduceIte, h1]
          exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
        · simp only [h0, h1, ↓reduceIte]
          exact continuousOn_const
    · funext j
      by_cases h0 : j.1 = 0
      · simp [h0]
      · by_cases h1 : j.1 = 1 <;> simp [h0, h1]
    · rw [hneg]
      funext j
      dsimp [eneg]
      by_cases h0 : j.1 = 0
      · simp [h0, Real.cos_pi]
      · by_cases h1 : j.1 = 1
        · simp [h1, Real.sin_pi]
        · simp [h0, h1]
    · intro t _
      unfold vecNormSq
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
      have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
        Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase j0) _ hj1_mem]
      have hoff :
          ∑ j ∈ (Finset.univ.erase j0).erase j1,
            (if j.1 = 0 then r * Real.cos (Real.pi * t)
             else if j.1 = 1 then r * Real.sin (Real.pi * t) else 0) ^ 2 = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hne1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have hne0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hv0 : j.1 ≠ 0 := fun h => hne0 (Fin.ext h)
        have hv1 : j.1 ≠ 1 := fun h => hne1 (Fin.ext h)
        simp [hv0, hv1]
      rw [hoff, add_zero]
      dsimp [j0, j1]
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * t)
      calc
        (r * Real.cos (Real.pi * t)) ^ 2 + (r * Real.sin (Real.pi * t)) ^ 2
          = r ^ 2 * (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [hcs]
        _ = r ^ 2 := mul_one _
  · let w : ℝ → Fin k → ℝ := fun t j => (1 - t) * e0 j + t * u j
    have hfn :
        sphereArcFromPole hk r u =
          fun t j => (r / Real.sqrt (vecNormSq (w t))) * w t j := by
      funext t j
      unfold sphereArcFromPole
      have hneg' : ¬ u = (fun j => if j.1 = 0 then -r else 0) := hneg
      simp [hneg', w, e0]
    rw [hfn]
    have he0_norm : vecNormSq e0 = r ^ 2 := by
      unfold vecNormSq
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
      have hoff : ∑ j ∈ Finset.univ.erase j0, (e0 j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hne0 : j ≠ j0 := Finset.ne_of_mem_erase hj
        have hv0 : j.1 ≠ 0 := fun h => hne0 (Fin.ext h)
        dsimp [e0]; simp [hv0]
      rw [hoff, add_zero]
      dsimp [e0, j0]
    have hw_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < vecNormSq (w t) := by
      intro t ht
      by_contra hle
      have hzero : vecNormSq (w t) = 0 := le_antisymm (not_lt.mp hle) (vecNormSq_nonneg _)
      have hcoord : ∀ j : Fin k, w t j = 0 := by
        intro j
        have hsq : (w t j) ^ 2 ≤ vecNormSq (w t) := by
          unfold vecNormSq
          exact Finset.single_le_sum (fun l _ => sq_nonneg (w t l)) (Finset.mem_univ j)
        rw [hzero] at hsq
        nlinarith [sq_nonneg (w t j)]
      by_cases ht0 : t = 0
      · have h0 := hcoord j0
        dsimp [w, e0, j0] at h0
        rw [ht0] at h0
        linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have htail : ∀ j : Fin k, j ≠ j0 → u j = 0 := by
          intro j hj
          have hjv : j.1 ≠ 0 := fun h => hj (Fin.ext h)
          have h := hcoord j
          dsimp [w, e0] at h
          simp [hjv] at h
          exact h.resolve_left (ne_of_gt ht_pos)
        have hu0_sq : (u j0) ^ 2 = r ^ 2 := by
          have hsum := hu
          unfold vecNormSq at hsum
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)] at hsum
          have hoff : ∑ j ∈ Finset.univ.erase j0, (u j) ^ 2 = 0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            rw [htail j (Finset.ne_of_mem_erase hj)]; ring
          rw [hoff, add_zero] at hsum
          exact hsum
        have hu0_neg : u j0 ≤ 0 := by
          have h := hcoord j0
          dsimp [w, e0, j0] at h
          have h1t : 0 ≤ 1 - t := by linarith [ht.2]
          have htu : t * u j0 = -(1 - t) * r := by linarith
          have htu_nonpos : t * u j0 ≤ 0 := by nlinarith
          nlinarith
        have hu0_eq : u j0 = -r := by
          have hsq : (u j0 - (-r)) * (u j0 - r) = 0 := by nlinarith [hu0_sq]
          rcases mul_eq_zero.mp hsq with h1 | h2
          · linarith
          · exfalso; linarith
        apply hneg
        funext j
        by_cases hj : j = j0
        · subst hj
          rw [hu0_eq]
          dsimp [eneg, j0]
        · have hjv : j.1 ≠ 0 := fun h => hj (Fin.ext h)
          dsimp [eneg]
          simp [hjv, htail j hj]
    have hw_cont : Continuous w :=
      continuous_pi (fun j =>
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))
    have hwnorm_cont : Continuous (fun t : ℝ => vecNormSq (w t)) :=
      continuous_finsetSum Finset.univ (fun j _ => ((continuous_apply j).comp hw_cont).pow 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.mpr (fun j => ?_)
      have hden_cont : ContinuousOn (fun t : ℝ => Real.sqrt (vecNormSq (w t))) (Set.Icc 0 1) :=
        (Real.continuous_sqrt.comp hwnorm_cont).continuousOn
      have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (vecNormSq (w t)) ≠ 0 :=
        fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hw_pos t ht))
      exact (continuousOn_const.div hden_cont hden_ne).mul
        ((continuous_apply j).comp hw_cont).continuousOn
    · funext j
      dsimp only
      have hw0 : w 0 = e0 := by
        funext l; dsimp [w]; ring
      rw [hw0, he0_norm, Real.sqrt_sq (le_of_lt hr), div_self (ne_of_gt hr), one_mul]
    · funext j
      dsimp only
      have hw1 : w 1 = u := by
        funext l; dsimp [w]; ring
      rw [hw1, hu, Real.sqrt_sq (le_of_lt hr), div_self (ne_of_gt hr), one_mul]
    · intro t ht
      have hpos := hw_pos t ht
      change ∑ j : Fin k, ((r / Real.sqrt (vecNormSq (w t))) * w t j) ^ 2 = r ^ 2
      have hpt :
          ∀ j : Fin k,
            ((r / Real.sqrt (vecNormSq (w t))) * w t j) ^ 2 =
              (r / Real.sqrt (vecNormSq (w t))) ^ 2 * (w t j) ^ 2 := by
        intro j; ring
      simp_rw [hpt, ← Finset.mul_sum]
      change (r / Real.sqrt (vecNormSq (w t))) ^ 2 * vecNormSq (w t) = r ^ 2
      rw [div_pow, Real.sq_sqrt (le_of_lt hpos), div_mul_cancel₀ _ (ne_of_gt hpos)]

/-- Connectedness of the Clifford minimal hypersurface `Σ_{1, m-1} ⊂ S^{m+1}` for every `m ≥ 2`. -/
theorem cliffordCarrier_isConnected {m : ℕ} (hm : 2 ≤ m) :
    IsConnected {x : Fin (m + 2) → ℝ |
      vecNormSq x = 1 ∧ (cliffordDefiningFunction m).val x = 0} := by
  let Sset : Set (Fin (m + 2) → ℝ) :=
    {x : Fin (m + 2) → ℝ | vecNormSq x = 1 ∧ (cliffordDefiningFunction m).val x = 0}
  refine ⟨⟨cliffordBasepoint m, cliffordBasepoint_mem hm⟩, ?_⟩
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set r1 : ℝ := 1 / Real.sqrt (m : ℝ)
  set r2 : ℝ := Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
  have hr1_pos : 0 < r1 := by dsimp [r1]; positivity
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (div_pos hm1_pos hm_pos)
  have hr1_sq : r1 ^ 2 = 1 / (m : ℝ) := by
    dsimp [r1]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hm_pos)]
  have hr2_sq : r2 ^ 2 = ((m : ℝ) - 1) / (m : ℝ) := by
    dsimp [r2]; exact Real.sq_sqrt (le_of_lt (div_pos hm1_pos hm_pos))
  have harc :
      ∀ x ∈ Sset, ∃ γ : ℝ → Fin (m + 2) → ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
        γ 0 = cliffordBasepoint m ∧
        γ 1 = x ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Sset := by
    intro x hx
    obtain ⟨hf1, hf2⟩ := clifford_factor_normSq hm hx.1 hx.2
    let u1 : Fin 2 → ℝ := fun j => x ⟨j.1, by omega⟩
    let u2 : Fin m → ℝ := fun j => x ⟨j.1 + 2, by omega⟩
    have hu1 : vecNormSq u1 = r1 ^ 2 := by
      unfold vecNormSq
      rw [Fin.sum_univ_two, hr1_sq]
      exact hf1
    have hu2 : vecNormSq u2 = r2 ^ 2 := by
      unfold vecNormSq
      rw [hr2_sq]
      exact hf2
    have h1 := sphereArcFromPole_props (by decide : 2 ≤ 2) hr1_pos hu1
    have h2 := sphereArcFromPole_props hm hr2_pos hu2
    let γ : ℝ → Fin (m + 2) → ℝ := fun t i =>
      if hlt : i.1 < 2 then
        sphereArcFromPole (by decide : 2 ≤ 2) r1 u1 t ⟨i.1, hlt⟩
      else
        sphereArcFromPole hm r2 u2 t ⟨i.1 - 2, by omega⟩
    refine ⟨γ, ?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.mpr (fun i => ?_)
      by_cases hlt : i.1 < 2
      · have hfn : (fun t => γ t i) =
            fun t => sphereArcFromPole (by decide : 2 ≤ 2) r1 u1 t ⟨i.1, hlt⟩ := by
          funext t; dsimp [γ]; simp [hlt]
        rw [hfn]
        exact (continuous_apply (⟨i.1, hlt⟩ : Fin 2)).comp_continuousOn h1.1
      · have hfn : (fun t => γ t i) =
            fun t => sphereArcFromPole hm r2 u2 t ⟨i.1 - 2, by omega⟩ := by
          funext t; dsimp [γ]; simp [hlt]
        rw [hfn]
        exact (continuous_apply (⟨i.1 - 2, by omega⟩ : Fin m)).comp_continuousOn h2.1
    · funext i
      dsimp [γ]
      split_ifs with hlt
      · rw [h1.2.1]
        unfold cliffordBasepoint
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceIte]; rfl
        · have hne2 : i.1 ≠ 2 := by omega
          simp [h0, hne2]
      · rw [h2.2.1]
        unfold cliffordBasepoint
        have hne0 : i.1 ≠ 0 := by omega
        by_cases h2eq : i.1 = 2
        · simp only [h2eq, Nat.sub_self, ↓reduceIte]; rfl
        · have hsub : i.1 - 2 ≠ 0 := by omega
          simp [hne0, h2eq, hsub]
    · funext i
      dsimp [γ]
      split_ifs with hlt
      · rw [h1.2.2.1]
      · rw [h2.2.2.1]
        dsimp [u2]
        congr 1; apply Fin.ext; dsimp; omega
    · intro t ht
      have ht1 := h1.2.2.2 t ht
      have ht2 := h2.2.2.2 t ht
      unfold vecNormSq at ht1 ht2
      rw [Fin.sum_univ_two, hr1_sq] at ht1
      rw [hr2_sq] at ht2
      have hγ_split :
          ∀ f : ℝ → Fin (m + 2) → ℝ,
            (∑ i : Fin (m + 2), f t i) =
              f t ⟨0, by omega⟩ + f t ⟨1, by omega⟩ +
                ∑ j : Fin m, f t ⟨j.1 + 2, by omega⟩ := by
        intro f
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h0eq : f t 0 = f t ⟨0, by omega⟩ := rfl
        have h1eq : f t (Fin.succ 0) = f t ⟨1, by omega⟩ := by congr 1
        have htail :
            (∑ j : Fin m, f t j.succ.succ) =
              ∑ j : Fin m, f t ⟨j.1 + 2, by omega⟩ := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hj : j.succ.succ = (⟨j.1 + 2, by omega⟩ : Fin (m + 2)) := by apply Fin.ext; dsimp
          rw [hj]
        rw [h0eq, h1eq, htail]
        ring
      have hγ0 : γ t ⟨0, by omega⟩ = sphereArcFromPole (by decide : 2 ≤ 2) r1 u1 t 0 := rfl
      have hγ1 : γ t ⟨1, by omega⟩ = sphereArcFromPole (by decide : 2 ≤ 2) r1 u1 t 1 := rfl
      have hγtail :
          (∑ j : Fin m, (γ t ⟨j.1 + 2, by omega⟩) ^ 2) =
            ∑ j : Fin m, (sphereArcFromPole hm r2 u2 t j) ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hnot : ¬ ((⟨j.1 + 2, by omega⟩ : Fin (m + 2)).1 < 2) := by dsimp; omega
        have hval : γ t ⟨j.1 + 2, by omega⟩ = sphereArcFromPole hm r2 u2 t j := by
          change (if hlt : (⟨j.1 + 2, by omega⟩ : Fin (m + 2)).1 < 2 then
              sphereArcFromPole (by decide : 2 ≤ 2) r1 u1 t ⟨_, hlt⟩
            else sphereArcFromPole hm r2 u2 t ⟨j.1 + 2 - 2, by omega⟩) = _
          rw [dite_eq_right_iff.mpr (fun h => absurd h hnot)]
          congr 1
        rw [hval]
      constructor
      · unfold vecNormSq
        rw [hγ_split (fun s i => (γ s i) ^ 2), hγ0, hγ1, hγtail, ht1, ht2]
        field_simp [ne_of_gt hm_pos]; ring
      · dsimp [cliffordDefiningFunction]
        rw [hγ_split (fun s i => cliffordWeight m i * (γ s i) ^ 2)]
        have hw0 : cliffordWeight m ⟨0, by omega⟩ = (m : ℝ) - 1 := rfl
        have hw1 : cliffordWeight m ⟨1, by omega⟩ = (m : ℝ) - 1 := rfl
        have hwtail :
            (∑ j : Fin m, cliffordWeight m ⟨j.1 + 2, by omega⟩ * (γ t ⟨j.1 + 2, by omega⟩) ^ 2) =
              -(∑ j : Fin m, (γ t ⟨j.1 + 2, by omega⟩) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hge : ¬ ((⟨j.1 + 2, by omega⟩ : Fin (m + 2)).1 < 2) := by dsimp; omega
          unfold cliffordWeight
          rw [ite_eq_right_iff.mpr (fun h => absurd h hge)]
          ring
        rw [hw0, hw1, hwtail, hγ0, hγ1, hγtail]
        have h12 :
            ((m : ℝ) - 1) * (sphereArcFromPole (by decide : 2 ≤ 2) r1 u1 t 0) ^ 2 +
              ((m : ℝ) - 1) * (sphereArcFromPole (by decide : 2 ≤ 2) r1 u1 t 1) ^ 2 =
              ((m : ℝ) - 1) *
                ((sphereArcFromPole (by decide : 2 ≤ 2) r1 u1 t 0) ^ 2 +
                  (sphereArcFromPole (by decide : 2 ≤ 2) r1 u1 t 1) ^ 2) := by ring
        rw [h12, ht1, ht2]
        field_simp [ne_of_gt hm_pos]; ring
  intro U V hU hV hUV hU_inter hV_inter
  obtain ⟨xU, hxU_S, hxU_U⟩ := hU_inter
  obtain ⟨xV, hxV_S, hxV_V⟩ := hV_inter
  have hbase_mem : cliffordBasepoint m ∈ Sset := cliffordBasepoint_mem hm
  rcases hUV hbase_mem with hbase_U | hbase_V
  · obtain ⟨γ, hγ_cont, hγ0, hγ1, hγS⟩ := harc xV hxV_S
    have hpre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont
    have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩; exact hUV (hγS t ht)
    have hitU : (γ '' Set.Icc (0 : ℝ) 1 ∩ U).Nonempty :=
      ⟨cliffordBasepoint m, ⟨0, ⟨le_refl 0, zero_le_one⟩, hγ0⟩, hbase_U⟩
    have hitV : (γ '' Set.Icc (0 : ℝ) 1 ∩ V).Nonempty :=
      ⟨xV, ⟨1, ⟨zero_le_one, le_refl 1⟩, hγ1⟩, hxV_V⟩
    obtain ⟨z, ⟨t, ht, rfl⟩, hz_UV⟩ := hpre U V hU hV hsub hitU hitV
    exact ⟨γ t, hγS t ht, hz_UV⟩
  · obtain ⟨γ, hγ_cont, hγ0, hγ1, hγS⟩ := harc xU hxU_S
    have hpre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont
    have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩; exact hUV (hγS t ht)
    have hitU : (γ '' Set.Icc (0 : ℝ) 1 ∩ U).Nonempty :=
      ⟨xU, ⟨1, ⟨zero_le_one, le_refl 1⟩, hγ1⟩, hxU_U⟩
    have hitV : (γ '' Set.Icc (0 : ℝ) 1 ∩ V).Nonempty :=
      ⟨cliffordBasepoint m, ⟨0, ⟨le_refl 0, zero_le_one⟩, hγ0⟩, hbase_V⟩
    obtain ⟨z, ⟨t, ht, rfl⟩, hz_UV⟩ := hpre U V hU hV hsub hitU hitV
    exact ⟨γ t, hγS t ht, hz_UV⟩

/-- **Clifford Minimal Hypersurface `Σ_{1, m-1} ⊂ S^{m+1}` (`∀ m ≥ 2`)**:
Verified concrete instance of `EmbeddedMinimalSphereHypersurface m` in every dimension `m ≥ 2`. -/
def cliffordMinimalHypersurface (m : ℕ) (hm : 2 ≤ m) : EmbeddedMinimalSphereHypersurface m where
  Phi := cliffordDefiningFunction m
  hDim := hm
  hConnected := cliffordCarrier_isConnected hm
  hRegular := fun x hx1 hx0 => by
    rw [clifford_sphereGradient_normSq m hx1 hx0]
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  hMinimal := fun x hx1 hx0 => clifford_scaledMeanCurvature_eq_zero hm hx1 hx0

/-! ### Universal Projector & Shape-Operator Identities on `EmbeddedMinimalSphereHypersurface` -/

lemma sphereGradient_dot_self_of_unit {d : ℕ} (Phi : TwiceDiffAmbientFunction d)
    {x : Fin d → ℝ} (hx1 : vecNormSq x = 1) :
    vecDot (sphereGradientVec Phi x) x = 0 := by
  unfold vecDot sphereGradientVec
  have hpt :
      ∀ i : Fin d,
        (Phi.grad x i - (∑ j : Fin d, Phi.grad x j * x j) * x i) * x i =
          Phi.grad x i * x i - (∑ j : Fin d, Phi.grad x j * x j) * (x i) ^ 2 := by
    intro i; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ i : Fin d, Phi.grad x i * x i) -
      (∑ j : Fin d, Phi.grad x j * x j) * vecNormSq x = 0
  rw [hx1]
  ring

lemma sphereUnitNormal_normSq_and_orth {d : ℕ} (Phi : TwiceDiffAmbientFunction d)
    {x : Fin d → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x)) :
    vecNormSq (sphereUnitNormalVec Phi x) = 1 ∧
    vecDot (sphereUnitNormalVec Phi x) x = 0 := by
  constructor
  · unfold vecNormSq sphereUnitNormalVec
    have hpt :
        ∀ i : Fin d,
          (sphereGradientVec Phi x i / Real.sqrt (vecNormSq (sphereGradientVec Phi x))) ^ 2 =
            (1 / (Real.sqrt (vecNormSq (sphereGradientVec Phi x))) ^ 2) *
              (sphereGradientVec Phi x i) ^ 2 := by
      intro i; ring
    simp_rw [hpt, ← Finset.mul_sum]
    change (1 / (Real.sqrt (vecNormSq (sphereGradientVec Phi x))) ^ 2) *
        vecNormSq (sphereGradientVec Phi x) = 1
    rw [Real.sq_sqrt (le_of_lt hreg), one_div_mul_cancel (ne_of_gt hreg)]
  · unfold vecDot sphereUnitNormalVec
    have hpt :
        ∀ i : Fin d,
          (sphereGradientVec Phi x i / Real.sqrt (vecNormSq (sphereGradientVec Phi x))) * x i =
            (1 / Real.sqrt (vecNormSq (sphereGradientVec Phi x))) *
              (sphereGradientVec Phi x i * x i) := by
      intro i; ring
    simp_rw [hpt, ← Finset.mul_sum]
    change (1 / Real.sqrt (vecNormSq (sphereGradientVec Phi x))) *
        vecDot (sphereGradientVec Phi x) x = 0
    rw [sphereGradient_dot_self_of_unit Phi hx1, mul_zero]

lemma tangentialProjector_basic_props {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x)) :
    (∀ i j : Fin (m + 2),
      tangentialProjectorEntry Phi x i j = tangentialProjectorEntry Phi x j i) ∧
    (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), tangentialProjectorEntry Phi x i j * x j = 0) ∧
    (∀ i : Fin (m + 2),
      ∑ j : Fin (m + 2),
        tangentialProjectorEntry Phi x i j * sphereUnitNormalVec Phi x j = 0) ∧
    (∀ i j : Fin (m + 2),
      ∑ k : Fin (m + 2),
        tangentialProjectorEntry Phi x i k * tangentialProjectorEntry Phi x k j =
          tangentialProjectorEntry Phi x i j) ∧
    (∑ i : Fin (m + 2), tangentialProjectorEntry Phi x i i) = (m : ℝ) := by
  obtain ⟨hnu1, hnux⟩ := sphereUnitNormal_normSq_and_orth Phi hx1 hreg
  set nu := sphereUnitNormalVec Phi x
  have hdelta_row :
      ∀ (v : Fin (m + 2) → ℝ) (i : Fin (m + 2)),
        (∑ j : Fin (m + 2), (if i = j then (1 : ℝ) else 0) * v j) = v i := by
    intro v i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else 0) * v j = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hij]
    rw [hoff, add_zero]; simp
  have hsymm :
      ∀ i j : Fin (m + 2),
        tangentialProjectorEntry Phi x i j = tangentialProjectorEntry Phi x j i := by
    intro i j
    unfold tangentialProjectorEntry
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]; ring
  have hPx :
      ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), tangentialProjectorEntry Phi x i j * x j = 0 := by
    intro i
    have hpt :
        ∀ j : Fin (m + 2),
          tangentialProjectorEntry Phi x i j * x j =
            (if i = j then (1 : ℝ) else 0) * x j - x i * (x j) ^ 2 - nu i * (nu j * x j) := by
      intro j; unfold tangentialProjectorEntry; dsimp [nu]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta_row x i, ← Finset.mul_sum]
    change x i - x i * vecNormSq x - nu i * vecDot nu x = 0
    rw [hx1, hnux]; ring
  have hPnu :
      ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), tangentialProjectorEntry Phi x i j * nu j = 0 := by
    intro i
    have hpt :
        ∀ j : Fin (m + 2),
          tangentialProjectorEntry Phi x i j * nu j =
            (if i = j then (1 : ℝ) else 0) * nu j - x i * (nu j * x j) - nu i * (nu j) ^ 2 := by
      intro j; unfold tangentialProjectorEntry; dsimp [nu]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta_row nu i, ← Finset.mul_sum]
    change nu i - x i * vecDot nu x - nu i * vecNormSq nu = 0
    rw [hnu1, hnux]; ring
  have hidem :
      ∀ i j : Fin (m + 2),
        ∑ k : Fin (m + 2),
          tangentialProjectorEntry Phi x i k * tangentialProjectorEntry Phi x k j =
            tangentialProjectorEntry Phi x i j := by
    intro i j
    have hpt :
        ∀ k : Fin (m + 2),
          tangentialProjectorEntry Phi x i k * tangentialProjectorEntry Phi x k j =
            (if j = k then (1 : ℝ) else 0) * tangentialProjectorEntry Phi x i k -
              x j * (tangentialProjectorEntry Phi x i k * x k) -
              nu j * (tangentialProjectorEntry Phi x i k * nu k) := by
      intro k
      rw [hsymm k j]
      conv_lhs =>
        arg 2
        unfold tangentialProjectorEntry
      dsimp [nu]
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · simp [hjk]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta_row (tangentialProjectorEntry Phi x i) j,
      ← Finset.mul_sum, hPx i, hPnu i]
    ring
  have htr : (∑ i : Fin (m + 2), tangentialProjectorEntry Phi x i i) = (m : ℝ) := by
    have hpt :
        ∀ i : Fin (m + 2),
          tangentialProjectorEntry Phi x i i = 1 - (x i) ^ 2 - (nu i) ^ 2 := by
      intro i; unfold tangentialProjectorEntry; dsimp [nu]; simp; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    change ((m + 2 : ℕ) : ℝ) * 1 - vecNormSq x - vecNormSq nu = (m : ℝ)
    rw [hx1, hnu1]; push_cast; ring
  exact ⟨hsymm, hPx, hPnu, hidem, htr⟩

lemma shapeOperator_basic_props {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0) :
    (∀ i j : Fin (m + 2),
      shapeOperatorEntry S.Phi x i j = shapeOperatorEntry S.Phi x j i) ∧
    (∀ i j : Fin (m + 2),
      ∑ k : Fin (m + 2),
        tangentialProjectorEntry S.Phi x i k * shapeOperatorEntry S.Phi x k j =
          shapeOperatorEntry S.Phi x i j) ∧
    (∀ i j : Fin (m + 2),
      ∑ k : Fin (m + 2),
        shapeOperatorEntry S.Phi x i k * tangentialProjectorEntry S.Phi x k j =
          shapeOperatorEntry S.Phi x i j) ∧
    (∑ i : Fin (m + 2), shapeOperatorEntry S.Phi x i i) = 0 := by
  have hreg := S.hRegular x hx1 hx0
  have hmin := S.hMinimal x hx1 hx0
  obtain ⟨hPsym, _, _, hPidem, hPtr⟩ := tangentialProjector_basic_props S.Phi hx1 hreg
  set P := tangentialProjectorEntry S.Phi x
  set nu := sphereUnitNormalVec S.Phi x
  set wn := Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))
  have hAsym :
      ∀ i j : Fin (m + 2),
        shapeOperatorEntry S.Phi x i j = shapeOperatorEntry S.Phi x j i := by
    intro i j
    unfold shapeOperatorEntry
    have hquad :
        (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P i k * S.Phi.hess x k l * P l j) =
          ∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P j k * S.Phi.hess x k l * P l i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [hPsym i l, hPsym k j, S.Phi.hess_symm x l k]
      ring
    change (-(∑ k, ∑ l, P i k * S.Phi.hess x k l * P l j) +
        (∑ k, S.Phi.grad x k * x k) * P i j) / wn =
      (-(∑ k, ∑ l, P j k * S.Phi.hess x k l * P l i) +
        (∑ k, S.Phi.grad x k * x k) * P j i) / wn
    rw [hquad, hPsym i j]
  have hPA :
      ∀ i j : Fin (m + 2),
        ∑ k : Fin (m + 2), P i k * shapeOperatorEntry S.Phi x k j =
          shapeOperatorEntry S.Phi x i j := by
    intro i j
    change (∑ k : Fin (m + 2), P i k *
        ((-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * S.Phi.hess x r l * P l j) +
          (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * P k j) / wn)) =
      (-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P i r * S.Phi.hess x r l * P l j) +
        (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * P i j) / wn
    have hpt :
        ∀ k : Fin (m + 2),
          P i k *
            ((-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * S.Phi.hess x r l * P l j) +
              (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * P k j) / wn) =
          (-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), (P i k * P k r) * (S.Phi.hess x r l * P l j)) +
            (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * (P i k * P k j)) / wn := by
      intro k
      have h1 :
          P i k * (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * S.Phi.hess x r l * P l j) =
            ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), (P i k * P k r) * (S.Phi.hess x r l * P l j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => by ring)
      rw [mul_div_assoc', mul_add, mul_neg, h1]
      ring
    simp_rw [hpt, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
      Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hPidem i j]
    have hdouble :
        (∑ k : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          (P i k * P k r) * (S.Phi.hess x r l * P l j)) =
          ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P i r * S.Phi.hess x r l * P l j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [← Finset.sum_mul, hPidem i r]; ring
    simp_rw [Finset.mul_sum]
    rw [hdouble]
  have hAP :
      ∀ i j : Fin (m + 2),
        ∑ k : Fin (m + 2), shapeOperatorEntry S.Phi x i k * P k j =
          shapeOperatorEntry S.Phi x i j := by
    intro i j
    have hpt :
        ∀ k : Fin (m + 2),
          shapeOperatorEntry S.Phi x i k * P k j = P j k * shapeOperatorEntry S.Phi x k i := by
      intro k; rw [hAsym i k, hPsym k j]; ring
    simp_rw [hpt]
    rw [hPA j i, hAsym j i]
  have hAtr : (∑ i : Fin (m + 2), shapeOperatorEntry S.Phi x i i) = 0 := by
    have htrP_hess :
        (∑ i : Fin (m + 2), ∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
          P i k * S.Phi.hess x k l * P l i) =
          (∑ k : Fin (m + 2), S.Phi.hess x k k) -
            (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), x k * S.Phi.hess x k l * x l) -
            (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), nu k * S.Phi.hess x k l * nu l) := by
      have hswap :
          (∑ i : Fin (m + 2), ∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
            P i k * S.Phi.hess x k l * P l i) =
          ∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P l k * S.Phi.hess x k l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hp :
            ∀ i : Fin (m + 2),
              P i k * S.Phi.hess x k l * P l i = (P l i * P i k) * S.Phi.hess x k l := by
          intro i; ring
        simp_rw [hp, ← Finset.sum_mul, hPidem l k]
      rw [hswap]
      have hexp :
          ∀ k l : Fin (m + 2),
            P l k * S.Phi.hess x k l =
              (if l = k then S.Phi.hess x k l else 0) -
                x k * S.Phi.hess x k l * x l -
                nu k * S.Phi.hess x k l * nu l := by
        intro k l
        dsimp [P]
        unfold tangentialProjectorEntry
        dsimp [nu]
        by_cases hlk : l = k
        · subst hlk; simp; ring
        · simp [hlk]; ring
      simp_rw [hexp, Finset.sum_sub_distrib]
      have hdiag :
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), if l = k then S.Phi.hess x k l else 0) =
            ∑ k : Fin (m + 2), S.Phi.hess x k k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp
      rw [hdiag]
    unfold shapeOperatorEntry
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    change (-(∑ i, ∑ k, ∑ l, P i k * S.Phi.hess x k l * P l i) +
        (∑ k, S.Phi.grad x k * x k) * (∑ i, P i i)) / wn = 0
    rw [htrP_hess, hPtr]
    have hnum :
        -((∑ k : Fin (m + 2), S.Phi.hess x k k) -
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), x k * S.Phi.hess x k l * x l) -
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), nu k * S.Phi.hess x k l * nu l)) +
          (∑ k : Fin (m + 2), S.Phi.grad x k * x k) * (m : ℝ) =
        scaledMeanCurvatureExpr S.Phi x := by
      unfold scaledMeanCurvatureExpr; dsimp [nu]; ring
    rw [hnum, hmin, zero_div]
  exact ⟨hAsym, hPA, hAP, hAtr⟩

/-- Exact matrix entry formula for the shape operator `A(x)` of `Σ_{1, m-1} ⊂ S^{m+1}`:
because `span{x, ν(x)}` is invariant under `D²Φ_m`, `P_x` commutes with `D²Φ_m`, yielding
`A_{ij}(x) = -(cliffordWeight m i / √(m - 1)) * P_{ij}(x)`. -/
theorem clifford_shapeOperatorEntry_eq {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : (cliffordDefiningFunction m).val x = 0)
    (i j : Fin (m + 2)) :
    shapeOperatorEntry (cliffordDefiningFunction m) x i j =
      -(cliffordWeight m i / Real.sqrt ((m : ℝ) - 1)) *
        tangentialProjectorEntry (cliffordDefiningFunction m) x i j := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hs_pos : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
  have hs_ne : Real.sqrt ((m : ℝ) - 1) ≠ 0 := ne_of_gt hs_pos
  have hs_sq : (Real.sqrt ((m : ℝ) - 1)) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (le_of_lt hm1_pos)
  have hw_sq := clifford_sphereGradient_normSq m hx1 hx0
  have hwn :
      Real.sqrt (vecNormSq (sphereGradientVec (cliffordDefiningFunction m) x)) =
        2 * Real.sqrt ((m : ℝ) - 1) := by
    rw [hw_sq]
    have h4 : (4 * ((m : ℝ) - 1)) = (2 : ℝ) ^ 2 * ((m : ℝ) - 1) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hreg : 0 < vecNormSq (sphereGradientVec (cliffordDefiningFunction m) x) := by
    rw [hw_sq]; linarith
  obtain ⟨hPsym, hPx, hPnu, _, _⟩ :=
    tangentialProjector_basic_props (cliffordDefiningFunction m) hx1 hreg
  set P := tangentialProjectorEntry (cliffordDefiningFunction m) x
  set nu := sphereUnitNormalVec (cliffordDefiningFunction m) x
  have hnu_eq : ∀ k : Fin (m + 2), nu k = (cliffordWeight m k * x k) / Real.sqrt ((m : ℝ) - 1) := by
    intro k
    dsimp [nu]
    unfold sphereUnitNormalVec
    rw [clifford_sphereGradientVec_eq m hx0 k, hwn]
    field_simp [hs_ne]
  -- Evaluate ∑_k P_{i k} * w_k * P_{k j} = w_i * P_{i j}:
  have hsum_wP :
      (∑ k : Fin (m + 2), P i k * (2 * cliffordWeight m k) * P k j) =
        2 * cliffordWeight m i * P i j := by
    -- Expand P_{i k} = δ_{i k} - x_i x_k - nu_i nu_k!
    have hwx_dot : (∑ k : Fin (m + 2), cliffordWeight m k * x k * P k j) = 0 := by
      have hpt :
          ∀ k : Fin (m + 2),
            cliffordWeight m k * x k * P k j =
              Real.sqrt ((m : ℝ) - 1) * (P j k * nu k) := by
        intro k
        rw [hPsym k j, hnu_eq k]
        field_simp [hs_ne]
      simp_rw [hpt, ← Finset.mul_sum, hPnu j, mul_zero]
    have hwnu_dot : (∑ k : Fin (m + 2), cliffordWeight m k * nu k * P k j) = 0 := by
      have hpt :
          ∀ k : Fin (m + 2),
            cliffordWeight m k * nu k * P k j =
              ((m : ℝ) - 2) * (P j k * nu k) +
                Real.sqrt ((m : ℝ) - 1) * (P j k * x k) := by
        intro k
        rw [hPsym k j, hnu_eq k]
        have h2 := cliffordWeight_sq_eq m k
        field_simp [hs_ne]
        simp only [hs_sq, h2]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hPnu j, hPx j]
      ring
    have hpt :
        ∀ k : Fin (m + 2),
          P i k * (2 * cliffordWeight m k) * P k j =
            (if i = k then 2 * cliffordWeight m i * P k j else 0) -
              2 * x i * (cliffordWeight m k * x k * P k j) -
              2 * nu i * (cliffordWeight m k * nu k * P k j) := by
      intro k
      dsimp [P]
      conv_lhs =>
        arg 1; arg 1
        unfold tangentialProjectorEntry
      dsimp [nu]
      by_cases hik : i = k
      · subst hik; simp; ring
      · simp [hik]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hwx_dot, hwnu_dot]
    have hdiag :
        (∑ k : Fin (m + 2), if i = k then 2 * cliffordWeight m i * P k j else 0) =
          2 * cliffordWeight m i * P i j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff :
          ∑ k ∈ Finset.univ.erase i,
            (if i = k then 2 * cliffordWeight m i * P k j else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
        simp [hik]
      rw [hoff, add_zero]; simp
    rw [hdiag]; ring
  unfold shapeOperatorEntry
  rw [clifford_grad_dot_self, hx0, mul_zero, zero_mul, add_zero, hwn]
  have hinner :
      (∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
        P i k * (cliffordDefiningFunction m).hess x k l * P l j) =
        ∑ k : Fin (m + 2), P i k * (2 * cliffordWeight m k) * P k j := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hoff :
        ∑ l ∈ Finset.univ.erase k,
          P i k * (cliffordDefiningFunction m).hess x k l * P l j = 0 := by
      refine Finset.sum_eq_zero (fun l hl => ?_)
      have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
      dsimp [cliffordDefiningFunction]; simp [hkl]
    rw [hoff, add_zero]
    dsimp [cliffordDefiningFunction]; simp
  change -(∑ k, ∑ l, P i k * (cliffordDefiningFunction m).hess x k l * P l j) /
      (2 * Real.sqrt ((m : ℝ) - 1)) = -(cliffordWeight m i / Real.sqrt ((m : ℝ) - 1)) * P i j
  rw [hinner, hsum_wP]
  field_simp [hs_ne]

/-- **Exact Nonzero Constant Second Fundamental Form `|A(x)|² = m` on `Σ_{1, m-1} ⊂ S^{m+1}`**:
Every point `x` on `cliffordMinimalHypersurface m hm` (`m ≥ 2`) has `shapeOperatorFrobSq Φ_m x = m`
(directly refuting the remark after Theorem 9.1 of L. Zeng `arXiv:2508.06123v1` asserting that
`λ₁(Σ^m) = m` forces `|A| ≡ 0` on closed embedded minimal hypersurfaces). -/
theorem clifford_shapeOperatorFrobSq_eq {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : (cliffordDefiningFunction m).val x = 0) :
    shapeOperatorFrobSq (cliffordDefiningFunction m) x = (m : ℝ) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hs_ne : Real.sqrt ((m : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm1_pos)
  have hs_sq : (Real.sqrt ((m : ℝ) - 1)) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (le_of_lt hm1_pos)
  have hw_sq := clifford_sphereGradient_normSq m hx1 hx0
  have hreg : 0 < vecNormSq (sphereGradientVec (cliffordDefiningFunction m) x) := by
    rw [hw_sq]; linarith
  obtain ⟨hPsym, _, _, hPidem, _⟩ :=
    tangentialProjector_basic_props (cliffordDefiningFunction m) hx1 hreg
  set P := tangentialProjectorEntry (cliffordDefiningFunction m) x
  set nu := sphereUnitNormalVec (cliffordDefiningFunction m) x
  have hwn :
      Real.sqrt (vecNormSq (sphereGradientVec (cliffordDefiningFunction m) x)) =
        2 * Real.sqrt ((m : ℝ) - 1) := by
    rw [hw_sq]
    have h4 : (4 * ((m : ℝ) - 1)) = (2 : ℝ) ^ 2 * ((m : ℝ) - 1) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hnu_sq :
      ∀ i : Fin (m + 2),
        (nu i) ^ 2 = ((cliffordWeight m i) ^ 2 * (x i) ^ 2) / ((m : ℝ) - 1) := by
    intro i
    dsimp [nu]
    unfold sphereUnitNormalVec
    rw [clifford_sphereGradientVec_eq m hx0 i, hwn]
    field_simp [hs_ne, ne_of_gt hm1_pos]
    simp only [hs_sq]
  unfold shapeOperatorFrobSq
  have hrow :
      ∀ i : Fin (m + 2),
        (∑ j : Fin (m + 2), (shapeOperatorEntry (cliffordDefiningFunction m) x i j) ^ 2) =
          ((cliffordWeight m i) ^ 2 / ((m : ℝ) - 1)) * P i i := by
    intro i
    have hpt :
        ∀ j : Fin (m + 2),
          (shapeOperatorEntry (cliffordDefiningFunction m) x i j) ^ 2 =
            ((cliffordWeight m i) ^ 2 / ((m : ℝ) - 1)) * (P i j * P j i) := by
      intro j
      rw [clifford_shapeOperatorEntry_eq hm hx1 hx0 i j, hPsym j i]
      field_simp [hs_ne, ne_of_gt hm1_pos]
      simp only [hs_sq]; ring
    simp_rw [hpt, ← Finset.mul_sum, hPidem i i]
  simp_rw [hrow]
  -- Evaluate ∑_i w_i² P_{i i} = ∑_i w_i² (1 - x_i² - nu_i²) = m (m - 1).
  have hsum_w2 : (∑ i : Fin (m + 2), (cliffordWeight m i) ^ 2) = 2 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 2 := by
    have hpt :
        ∀ i : Fin (m + 2),
          (cliffordWeight m i) ^ 2 = ((m : ℝ) - 2) * cliffordWeight m i + ((m : ℝ) - 1) :=
      cliffordWeight_sq_eq m
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, cliffordWeight_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hsum_w2x2 : (∑ i : Fin (m + 2), (cliffordWeight m i) ^ 2 * (x i) ^ 2) = (m : ℝ) - 1 := by
    have hpt :
        ∀ i : Fin (m + 2),
          (cliffordWeight m i) ^ 2 * (x i) ^ 2 =
            ((m : ℝ) - 2) * (cliffordWeight m i * (x i) ^ 2) + ((m : ℝ) - 1) * (x i) ^ 2 := by
      intro i; rw [cliffordWeight_sq_eq m i]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    change ((m : ℝ) - 2) * (cliffordDefiningFunction m).val x +
        ((m : ℝ) - 1) * vecNormSq x = (m : ℝ) - 1
    rw [hx0, hx1]; ring
  have hsum_w2nu2 :
      (∑ i : Fin (m + 2), (cliffordWeight m i) ^ 2 * (nu i) ^ 2) =
        (m : ℝ) ^ 2 - 3 * (m : ℝ) + 3 := by
    have hpt :
        ∀ i : Fin (m + 2),
          (cliffordWeight m i) ^ 2 * (nu i) ^ 2 =
            (((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1)) * ((cliffordWeight m i) ^ 2 * (x i) ^ 2) +
              2 * ((m : ℝ) - 2) * (cliffordWeight m i * (x i) ^ 2) +
              ((m : ℝ) - 1) * (x i) ^ 2 := by
      intro i
      rw [hnu_sq i]
      have h2 := cliffordWeight_sq_eq m i
      have h4 :
          (cliffordWeight m i) ^ 4 =
            ((m : ℝ) - 2) ^ 2 * (cliffordWeight m i) ^ 2 +
              2 * ((m : ℝ) - 2) * ((m : ℝ) - 1) * cliffordWeight m i +
              ((m : ℝ) - 1) ^ 2 := by
        calc
          (cliffordWeight m i) ^ 4 = ((cliffordWeight m i) ^ 2) ^ 2 := by ring
          _ = (((m : ℝ) - 2) * cliffordWeight m i + ((m : ℝ) - 1)) ^ 2 := by rw [h2]
          _ = _ := by ring
      field_simp [ne_of_gt hm1_pos]
      nlinarith [h4]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w2x2]
    change (((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1)) * ((m : ℝ) - 1) +
        2 * ((m : ℝ) - 2) * (cliffordDefiningFunction m).val x +
        ((m : ℝ) - 1) * vecNormSq x = _
    rw [hx0, hx1]
    field_simp [ne_of_gt hm1_pos]; ring
  have hexp :
      ∀ i : Fin (m + 2),
        ((cliffordWeight m i) ^ 2 / ((m : ℝ) - 1)) * P i i =
          (1 / ((m : ℝ) - 1)) *
            ((cliffordWeight m i) ^ 2 -
              (cliffordWeight m i) ^ 2 * (x i) ^ 2 -
              (cliffordWeight m i) ^ 2 * (nu i) ^ 2) := by
    intro i
    dsimp [P]
    unfold tangentialProjectorEntry
    dsimp [nu]
    simp only [↓reduceIte]
    ring
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_w2, hsum_w2x2, hsum_w2nu2]
  field_simp [ne_of_gt hm1_pos]; ring

/-- **Sharp Asymmetric Principal-Curvature Bounds on `Σ_{1, m-1} ⊂ S^{m+1}`**:
At every point `x ∈ Σ_{1, m-1}` (`m ≥ 2`) and for every ambient vector `u : Fin (m + 2) → ℝ`,
`-√(m - 1) * ‖P_x u‖² ≤ ⟨u, A(x) u⟩ ≤ (1 / √(m - 1)) * ‖P_x u‖²`
(attaining `κ_- = √(m - 1)` and `κ_+ = 1 / √(m - 1)`, whose asymmetric maximum `κ_-² = m - 1`
exceeds Ruihan Chen's symmetric threshold `m / 2` for every `m ≥ 3`). -/
theorem clifford_shapeOperator_asymmetric_bounds {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : (cliffordDefiningFunction m).val x = 0)
    (u : Fin (m + 2) → ℝ) :
    -(Real.sqrt ((m : ℝ) - 1)) *
        vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry (cliffordDefiningFunction m) x i j * u j) ≤
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        u i * shapeOperatorEntry (cliffordDefiningFunction m) x i j * u j) ∧
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        u i * shapeOperatorEntry (cliffordDefiningFunction m) x i j * u j) ≤
      (1 / Real.sqrt ((m : ℝ) - 1)) *
        vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry (cliffordDefiningFunction m) x i j * u j) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hs_pos : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
  have hs_ne : Real.sqrt ((m : ℝ) - 1) ≠ 0 := ne_of_gt hs_pos
  have hs_sq : (Real.sqrt ((m : ℝ) - 1)) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (le_of_lt hm1_pos)
  have hw_sq := clifford_sphereGradient_normSq m hx1 hx0
  have hreg : 0 < vecNormSq (sphereGradientVec (cliffordDefiningFunction m) x) := by
    rw [hw_sq]; linarith
  obtain ⟨hPsym, _, _, _, _⟩ :=
    tangentialProjector_basic_props (cliffordDefiningFunction m) hx1 hreg
  obtain ⟨_, hPA, hAP, _⟩ :=
    shapeOperator_basic_props (cliffordMinimalHypersurface m hm) hx1 hx0
  set P := tangentialProjectorEntry (cliffordDefiningFunction m) x
  set A := shapeOperatorEntry (cliffordDefiningFunction m) x
  let z : Fin (m + 2) → ℝ := fun i => ∑ j : Fin (m + 2), P i j * u j
  -- Because A = P A P and P = Pᵀ, ⟨u, A u⟩ = ⟨z, A z⟩ = -(1 / √(m - 1)) ∑_i w_i z_i²!
  have hquad_eq :
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), u i * A i j * u j) =
        -(1 / Real.sqrt ((m : ℝ) - 1)) * ∑ i : Fin (m + 2), cliffordWeight m i * (z i) ^ 2 := by
    -- First show ∑_j A_{i j} u_j = -(w_i / √(m - 1)) * z_i:
    have hAu :
        ∀ i : Fin (m + 2),
          (∑ j : Fin (m + 2), A i j * u j) =
            -(cliffordWeight m i / Real.sqrt ((m : ℝ) - 1)) * z i := by
      intro i
      have hpt :
          ∀ j : Fin (m + 2),
            A i j * u j = -(cliffordWeight m i / Real.sqrt ((m : ℝ) - 1)) * (P i j * u j) := by
        intro j
        dsimp [A, P]
        rw [clifford_shapeOperatorEntry_eq hm hx1 hx0 i j]
        ring
      simp_rw [hpt, ← Finset.mul_sum]
      rfl
    -- Also A = Pᵀ A implies ∑_i u_i (A u)_i = ∑_i z_i (A u)_i:
    have huAu :
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), u i * A i j * u j) =
          ∑ k : Fin (m + 2), z k * (∑ j : Fin (m + 2), A k j * u j) := by
      have hrow :
          ∀ i : Fin (m + 2),
            (∑ j : Fin (m + 2), u i * A i j * u j) =
              ∑ k : Fin (m + 2), (P k i * u i) * (∑ j : Fin (m + 2), A k j * u j) := by
        intro i
        have hPA_u :
            (∑ j : Fin (m + 2), A i j * u j) =
              ∑ k : Fin (m + 2), P k i * (∑ j : Fin (m + 2), A k j * u j) := by
          have h1 :
              ∀ j : Fin (m + 2), A i j * u j = ∑ k : Fin (m + 2), P k i * (A k j * u j) := by
            intro j
            have h2 : A i j = ∑ k : Fin (m + 2), P k i * A k j := by
              have hPA_ij : ∑ k : Fin (m + 2), P i k * A k j = A i j := hPA i j
              rw [← hPA_ij]
              refine Finset.sum_congr rfl (fun k _ => by rw [hPsym i k])
            rw [h2, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => by ring)
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => by rw [← Finset.mul_sum])
        have hlhs :
            (∑ j : Fin (m + 2), u i * A i j * u j) = u i * ∑ j : Fin (m + 2), A i j * u j := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hlhs, hPA_u, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      simp_rw [hrow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_mul]
    rw [huAu]
    simp_rw [hAu]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hquad_eq]
  have hw_bounds : ∀ i : Fin (m + 2), (-1 : ℝ) ≤ cliffordWeight m i ∧ cliffordWeight m i ≤ (m : ℝ) - 1 := by
    intro i
    unfold cliffordWeight
    split_ifs <;> constructor <;> linarith
  have hsum_le :
      (∑ i : Fin (m + 2), cliffordWeight m i * (z i) ^ 2) ≤ ((m : ℝ) - 1) * vecNormSq z := by
    unfold vecNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact mul_le_mul_of_nonneg_right (hw_bounds i).2 (sq_nonneg _)
  have hsum_ge :
      -vecNormSq z ≤ ∑ i : Fin (m + 2), cliffordWeight m i * (z i) ^ 2 := by
    unfold vecNormSq
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 := mul_le_mul_of_nonneg_right (hw_bounds i).1 (sq_nonneg (z i))
    linarith
  have hinv_nn : 0 ≤ 1 / Real.sqrt ((m : ℝ) - 1) := by positivity
  constructor
  · have hm1 := mul_le_mul_of_nonneg_left hsum_le hinv_nn
    have hsimp :
        -(1 / Real.sqrt ((m : ℝ) - 1)) * (((m : ℝ) - 1) * vecNormSq z) =
          -(Real.sqrt ((m : ℝ) - 1)) * vecNormSq z := by
      field_simp [hs_ne]
      nlinarith [hs_sq]
    change -(Real.sqrt ((m : ℝ) - 1)) * vecNormSq z ≤ _
    linarith
  · have hm2 := mul_le_mul_of_nonneg_left hsum_ge hinv_nn
    change _ ≤ (1 / Real.sqrt ((m : ℝ) - 1)) * vecNormSq z
    linarith

/-- Ambient quadratic product function `q(x) = x_0 * x_2` (`m ≥ 2`) on `ℝ^{m+2}`. -/
def cliffordQuadFunction (m : ℕ) (hm : 2 ≤ m) : TwiceDiffAmbientFunction (m + 2) where
  val := fun x => x ⟨0, by omega⟩ * x ⟨2, by omega⟩
  grad := fun x i =>
    (if i = ⟨0, by omega⟩ then x ⟨2, by omega⟩ else 0) +
    (if i = ⟨2, by omega⟩ then x ⟨0, by omega⟩ else 0)
  hess := fun _ i j =>
    (if i = ⟨0, by omega⟩ ∧ j = ⟨2, by omega⟩ then 1 else 0) +
    (if i = ⟨2, by omega⟩ ∧ j = ⟨0, by omega⟩ then 1 else 0)
  grad_continuous := by
    refine continuous_pi (fun i => Continuous.add ?_ ?_)
    · by_cases h : i = ⟨0, by omega⟩
      · simp only [h, ↓reduceIte]; exact continuous_apply _
      · simp only [h, ↓reduceIte]; exact continuous_const
    · by_cases h : i = ⟨2, by omega⟩
      · simp only [h, ↓reduceIte]; exact continuous_apply _
      · simp only [h, ↓reduceIte]; exact continuous_const
  hess_continuous := continuous_const
  hess_symm := fun _ i j => by
    by_cases h0i : i = ⟨0, by omega⟩ <;> by_cases h2j : j = ⟨2, by omega⟩ <;>
      by_cases h2i : i = ⟨2, by omega⟩ <;> by_cases h0j : j = ⟨0, by omega⟩ <;>
      simp [h0i, h2j, h2i, h0j, add_comm]
  hasDerivAt_val := fun x v => by
    let i0 : Fin (m + 2) := ⟨0, by omega⟩
    let i2 : Fin (m + 2) := ⟨2, by omega⟩
    have hi02 : i0 ≠ i2 := by
      intro h; have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
    have hl0 : HasDerivAt (fun t : ℝ => x i0 + t * v i0) (v i0) 0 := by
      have hm0 := (hasDerivAt_id' (0 : ℝ)).mul_const (v i0)
      exact ((hasDerivAt_const (0 : ℝ) (x i0)).add hm0).congr_deriv (by ring)
    have hl2 : HasDerivAt (fun t : ℝ => x i2 + t * v i2) (v i2) 0 := by
      have hm2 := (hasDerivAt_id' (0 : ℝ)).mul_const (v i2)
      exact ((hasDerivAt_const (0 : ℝ) (x i2)).add hm2).congr_deriv (by ring)
    have hmul := (hl0.mul hl2).congr_deriv (show v i0 * (x i2 + 0 * v i2) + (x i0 + 0 * v i0) * v i2 =
        x i2 * v i0 + x i0 * v i2 by ring)
    have hsum :
        (∑ i : Fin (m + 2),
          ((if i = i0 then x i2 else 0) + (if i = i2 then x i0 else 0)) * v i) =
          x i2 * v i0 + x i0 * v i2 := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hs0 : (∑ i : Fin (m + 2), (if i = i0 then x i2 else 0) * v i) = x i2 * v i0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have hoff : ∑ i ∈ Finset.univ.erase i0, (if i = i0 then x i2 else 0) * v i = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          simp [Finset.ne_of_mem_erase hi]
        rw [hoff, add_zero]; simp
      have hs2 : (∑ i : Fin (m + 2), (if i = i2 then x i0 else 0) * v i) = x i0 * v i2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i2)]
        have hoff : ∑ i ∈ Finset.univ.erase i2, (if i = i2 then x i0 else 0) * v i = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          simp [Finset.ne_of_mem_erase hi]
        rw [hoff, add_zero]; simp
      rw [hs0, hs2]
    rw [hsum]
    exact hmul
  hasDerivAt_grad := fun x v i => by
    have h02 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨2, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    by_cases h0 : i = ⟨0, by omega⟩
    · subst h0
      simp only [↓reduceIte, h02, add_zero, true_and, false_and]
      have hl2 :
          HasDerivAt (fun t : ℝ => x ⟨2, by omega⟩ + t * v ⟨2, by omega⟩) (v ⟨2, by omega⟩) 0 := by
        have hm2 := (hasDerivAt_id' (0 : ℝ)).mul_const (v ⟨2, by omega⟩)
        exact ((hasDerivAt_const (0 : ℝ) (x ⟨2, by omega⟩)).add hm2).congr_deriv (by ring)
      have hsum :
          (∑ j : Fin (m + 2), (if j = (⟨2, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0) * v j) =
            v ⟨2, by omega⟩ := by
        simp
      rw [hsum]; exact hl2
    · by_cases h2 : i = ⟨2, by omega⟩
      · subst h2
        simp only [h0, ↓reduceIte, zero_add, true_and, false_and]
        have hl0 :
            HasDerivAt (fun t : ℝ => x ⟨0, by omega⟩ + t * v ⟨0, by omega⟩) (v ⟨0, by omega⟩) 0 := by
          have hm0 := (hasDerivAt_id' (0 : ℝ)).mul_const (v ⟨0, by omega⟩)
          exact ((hasDerivAt_const (0 : ℝ) (x ⟨0, by omega⟩)).add hm0).congr_deriv (by ring)
        have hsum :
            (∑ j : Fin (m + 2), (if j = (⟨0, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0) * v j) =
              v ⟨0, by omega⟩ := by
          change (∑ j : Fin (m + 2), (if j = (0 : Fin (m + 2)) then (1 : ℝ) else 0) * v j) =
            v (0 : Fin (m + 2))
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 2)))]
          have hoff : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 2)),
              (if j = (0 : Fin (m + 2)) then (1 : ℝ) else 0) * v j = 0 :=
            Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
          rw [hoff, add_zero]; simp
        rw [hsum]; exact hl0
      · simp only [h0, h2, ↓reduceIte, add_zero, false_and, zero_mul, Finset.sum_const_zero]
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- **Exact Higher Eigenfunction `Δ_Σ (x_0 x_2) + 2 m (x_0 x_2) = 0` on `Σ_{1, m-1} ⊂ S^{m+1}`**:
Verifies that `q(x) = x_0 x_2` is an eigenfunction of `minimalSurfaceLaplaceBeltrami` on
`cliffordMinimalHypersurface m hm` with eigenvalue `λ = 2 m` (matching Ruihan Chen
`arXiv:2611.26893v2`, Section 7 sharpness at `m = 2`). -/
theorem clifford_quadratic_eigenfunction {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : (cliffordDefiningFunction m).val x = 0) :
    minimalSurfaceLaplaceBeltrami
      (cliffordDefiningFunction m) (cliffordQuadFunction m hm) x +
      (2 * (m : ℝ)) * (cliffordQuadFunction m hm).val x = 0 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hs_ne : Real.sqrt ((m : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm1_pos)
  have hs_sq : (Real.sqrt ((m : ℝ) - 1)) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (le_of_lt hm1_pos)
  have hw_sq := clifford_sphereGradient_normSq m hx1 hx0
  have hwn :
      Real.sqrt (vecNormSq (sphereGradientVec (cliffordDefiningFunction m) x)) =
        2 * Real.sqrt ((m : ℝ) - 1) := by
    rw [hw_sq]
    have h4 : (4 * ((m : ℝ) - 1)) = (2 : ℝ) ^ 2 * ((m : ℝ) - 1) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  let i0 : Fin (m + 2) := ⟨0, by omega⟩
  let i2 : Fin (m + 2) := ⟨2, by omega⟩
  have hi02 : i0 ≠ i2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
  have hbilin :
      ∀ v : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          v i * (cliffordQuadFunction m hm).hess x i j * v j) = 2 * v i0 * v i2 := by
    intro v
    have hpt :
        ∀ i j : Fin (m + 2),
          v i * (cliffordQuadFunction m hm).hess x i j * v j =
            (if i = i0 then (if j = i2 then v i0 * v i2 else 0) else 0) +
            (if i = i2 then (if j = i0 then v i2 * v i0 else 0) else 0) := by
      intro i j
      dsimp [cliffordQuadFunction]
      change v i * ((if i = i0 ∧ j = i2 then 1 else 0) +
          (if i = i2 ∧ j = i0 then 1 else 0)) * v j = _
      by_cases h1 : i = i0
      · subst h1; by_cases hj : j = i2 <;> simp [hj, hi02]
      · by_cases h3 : i = i2
        · subst h3; by_cases hj : j = i0 <;> simp [h1, hj]
        · simp [h1, h3]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp; ring
  unfold minimalSurfaceLaplaceBeltrami
  have htr : (∑ i : Fin (m + 2), (cliffordQuadFunction m hm).hess x i i) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    dsimp [cliffordQuadFunction]
    change (if i = i0 ∧ i = i2 then (1 : ℝ) else 0) + (if i = i2 ∧ i = i0 then 1 else 0) = 0
    by_cases h0 : i = i0
    · subst h0; simp [hi02]
    · simp [h0]
  have hgrad_x :
      (∑ i : Fin (m + 2), (cliffordQuadFunction m hm).grad x i * x i) = 2 * x i0 * x i2 := by
    dsimp [cliffordQuadFunction]
    change (∑ i : Fin (m + 2), ((if i = i0 then x i2 else 0) + (if i = i2 then x i0 else 0)) * x i) = _
    simp_rw [add_mul, Finset.sum_add_distrib]
    simp; ring
  have hnu0 :
      sphereUnitNormalVec (cliffordDefiningFunction m) x i0 =
        Real.sqrt ((m : ℝ) - 1) * x i0 := by
    unfold sphereUnitNormalVec
    rw [clifford_sphereGradientVec_eq m hx0 i0, hwn]
    have hw0 : cliffordWeight m i0 = (m : ℝ) - 1 := rfl
    rw [hw0]
    field_simp [hs_ne]
    simp only [hs_sq]; ring
  have hnu2 :
      sphereUnitNormalVec (cliffordDefiningFunction m) x i2 =
        -(1 / Real.sqrt ((m : ℝ) - 1)) * x i2 := by
    unfold sphereUnitNormalVec
    rw [clifford_sphereGradientVec_eq m hx0 i2, hwn]
    have hw2 : cliffordWeight m i2 = -1 := rfl
    rw [hw2]
    field_simp [hs_ne]
  rw [htr, hbilin x, hbilin (sphereUnitNormalVec (cliffordDefiningFunction m) x),
    hnu0, hnu2, hgrad_x]
  change (0 - 2 * x i0 * x i2 -
      2 * (Real.sqrt ((m : ℝ) - 1) * x i0) * (-(1 / Real.sqrt ((m : ℝ) - 1)) * x i2) -
      (m : ℝ) * (2 * x i0 * x i2)) + 2 * (m : ℝ) * (x i0 * x i2) = 0
  field_simp [hs_ne]
  ring

end TruthMines.YauMinimalHypersurfaceEigenvalue
