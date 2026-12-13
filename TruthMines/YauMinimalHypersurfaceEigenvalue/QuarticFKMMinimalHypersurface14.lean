import TruthMines.YauMinimalHypersurfaceEigenvalue.AsymmetricSpectralPinchingAndCliffordRigidity

/-!
# Quartic Ferus-Karcher-Münzner Minimal Hypersurface `M¹⁴ ⊂ S¹⁵` Beyond Simons and Chen Prop. 7.1

Constructs in pure-kernel Lean 4 the closed connected embedded non-Clifford quartic isoparametric
minimal hypersurface `M¹⁴ ⊂ S¹⁵ ⊂ ℝ¹⁶` (`g = 4` distinct principal curvatures with multiplicities
`(m₁, m₂) = (4, 3)`, D. Ferus, H. Karcher, and H.-F. Münzner, *Math. Ann.* 257, 1981, 473–502) as a
concrete `fkmMinimalHypersurface14 : EmbeddedMinimalSphereHypersurface 14` with `C³` ambient
defining polynomial `fkmDefiningFunction3 : ThriceDiffAmbientFunction 16`:

`Φ(x) = (8 / 7) * (vecNormSq x)² - 2 * ∑ a : Fin 5, (⟨P_a x, x⟩)²`,

where `P₀, P₁, P₂, P₃, P₄` are five symmetric trace-free orthogonal involutions on `ℝ¹⁶` satisfying
`P_a P_b + P_b P_a = 2 δ_{ab} I₁₆`, and establishes:

1. **Regularity, minimality, connectedness, and non-Simons / non-Chen curvature certificates**:
   - `fkm14_shapeOperatorFrobSq_eq_42`: `|A_x|_F² = 42 = 3 * 14 > 14` at every `x ∈ M¹⁴` (strictly
     outside Simons' `|A|_F² ≤ 14` classification, hence neither totally geodesic nor a Clifford
     torus).
   - `fkm14_violates_chen_operator_norm_pinching`: at `x₀ = fkmBasepoint14` and unit tangent vector
     `u₀ = stdBasisVec 13`, `‖P_{x₀} u₀‖² = 1`, `⟨u₀, A_{x₀} u₀⟩ = -(2 + √7) / √3`, and
     `14 < 2 * ⟨u₀, A_{x₀} u₀⟩²` (`≈ 14.3887 > 14`), directly violating Ruihan Chen
     (`arXiv:2611.26893v2`, Section 7, Proposition 7.1)'s hypothesis `2 max_M ‖A‖_op² ≤ 14`.
2. **Asymmetric principal-curvature bounds & open-neighborhood Choi-Wang-free spectral exclusion**:
   - `fkm14_asymmetric_principal_curvature_bounds`: `-(27 / 10) ‖P_x u‖² ≤ ⟨u, A_x u⟩ ≤ (23 / 10) ‖P_x u‖²`
     for all `x ∈ M¹⁴` and `u ∈ ℝ¹⁶`.
   - `fkm14_regime_intrinsicSpectralExcludes`: `intrinsicSpectralExcludes 14 (27 / 10) (23 / 10)`
     holds unconditionally — covering both `fkmMinimalHypersurface14` and every non-isoparametric
     variable-curvature minimal hypersurface in `S¹⁵` whose principal curvatures lie in the open-interior
     neighborhood `[-27 / 10, 23 / 10]`, despite `2 * max((27/10)², (23/10)²) = 729 / 50 > 14`.
3. **Attainment-free higher-eigenvalue advance over Chen Prop. 7.1 Part 1**:
   - `fkm14_higher_eigenvalue_improves_chen`: under `trueFirstEigenvalue fkmMinimalHypersurface14 = 14`
     (with **zero** first-eigenfunction attainment hypothesis), every non-zero `C³` eigenfunction
     `f3 ⊥ V_X` with `0 < lam` satisfies `(173 / 10 : ℝ) ≤ lam` (`17.3`), strictly improving Chen
     Prop. 7.1 Eq. `(7.1)` (`2 * (15 - max_M ‖A‖_op²) = (46 - 16 √7) / 3 < 15.62`).
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: `(Bool × Bool × Fin 4)` Indexing of `ℝ¹⁶` & Symmetric Clifford System `P₀..P₄` -/

/-- Outer half bit `h ∈ Bool` (`false` on `0..7`, `true` on `8..15`) of `i : Fin 16`. -/
def half16 (i : Fin 16) : Bool := decide (8 ≤ i.1)

/-- Middle `ℝ⁴`-block bit `b ∈ Bool` (`false` on `0..3, 8..11`, `true` on `4..7, 12..15`). -/
def blk16 (i : Fin 16) : Bool := decide (4 ≤ i.1 % 8)

/-- Quaternion coordinate `s ∈ Fin 4` (`i.1 % 4`) of `i : Fin 16`. -/
def slot16 (i : Fin 16) : Fin 4 := ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩

/-- Reconstruction of `Fin 16` from `(h, b, s) : Bool × Bool × Fin 4`. -/
def mk16 (h b : Bool) (s : Fin 4) : Fin 16 :=
  ⟨(if h then 8 else 0) + (if b then 4 else 0) + s.1, by cases h <;> cases b <;> simp <;> omega⟩

lemma mk16_eta (i : Fin 16) : mk16 (half16 i) (blk16 i) (slot16 i) = i := by
  revert i; decide

lemma half16_mk16 (h b : Bool) (s : Fin 4) : half16 (mk16 h b s) = h := by
  revert h b s; decide

lemma blk16_mk16 (h b : Bool) (s : Fin 4) : blk16 (mk16 h b s) = b := by
  revert h b s; decide

lemma slot16_mk16 (h b : Bool) (s : Fin 4) : slot16 (mk16 h b s) = s := by
  revert h b s; decide

/-- Reindexing any sum over `Fin 16` as a triple sum over `Bool × Bool × Fin 4`. -/
lemma sum_fin16_eq_triple (F : Fin 16 → ℝ) :
    (∑ i : Fin 16, F i) =
      ∑ h : Bool, ∑ b : Bool, ∑ s : Fin 4, F (mk16 h b s) := by
  let e : Bool × Bool × Fin 4 ≃ Fin 16 :=
    { toFun := fun p => mk16 p.1 p.2.1 p.2.2
      invFun := fun i => (half16 i, blk16 i, slot16 i)
      left_inv := fun ⟨h, b, s⟩ => by
        simp [half16_mk16, blk16_mk16, slot16_mk16]
      right_inv := mk16_eta }
  rw [← Equiv.sum_comp e F]
  simp [Fintype.sum_prod_type, e]

/-- Left-multiplication integer `4 × 4` matrices for imaginary unit quaternions `i, j, k`. -/
def quatImgInt (c : Fin 3) (r s : Fin 4) : ℤ :=
  match c.1 with
  | 0 =>
      if r.1 = 0 ∧ s.1 = 1 then -1
      else if r.1 = 1 ∧ s.1 = 0 then 1
      else if r.1 = 2 ∧ s.1 = 3 then -1
      else if r.1 = 3 ∧ s.1 = 2 then 1
      else 0
  | 1 =>
      if r.1 = 0 ∧ s.1 = 2 then -1
      else if r.1 = 2 ∧ s.1 = 0 then 1
      else if r.1 = 1 ∧ s.1 = 3 then 1
      else if r.1 = 3 ∧ s.1 = 1 then -1
      else 0
  | _ =>
      if r.1 = 0 ∧ s.1 = 3 then -1
      else if r.1 = 3 ∧ s.1 = 0 then 1
      else if r.1 = 1 ∧ s.1 = 2 then -1
      else if r.1 = 2 ∧ s.1 = 1 then 1
      else 0

/-- `8 × 8` integer symmetric Clifford block `B_a` on `(Bool × Fin 4)` (replicated across `blk16`). -/
def fkmBlockInt (a : Fin 5) (hi : Bool) (si : Fin 4) (hj : Bool) (sj : Fin 4) : ℤ :=
  match a.1 with
  | 0 => if hi = hj ∧ si = sj then (if hi then -1 else 1) else 0
  | 1 => if hi ≠ hj ∧ si = sj then 1 else 0
  | 2 => if hi = false ∧ hj = true then -quatImgInt 0 si sj
         else if hi = true ∧ hj = false then quatImgInt 0 si sj else 0
  | 3 => if hi = false ∧ hj = true then -quatImgInt 1 si sj
         else if hi = true ∧ hj = false then quatImgInt 1 si sj else 0
  | _ => if hi = false ∧ hj = true then -quatImgInt 2 si sj
         else if hi = true ∧ hj = false then quatImgInt 2 si sj else 0

lemma fkmBlockInt_symm :
    ∀ (a : Fin 5) (hi : Bool) (si : Fin 4) (hj : Bool) (sj : Fin 4),
      fkmBlockInt a hi si hj sj = fkmBlockInt a hj sj hi si := by decide

lemma fkmBlockInt_trace :
    ∀ (a : Fin 5) (s : Fin 4),
      fkmBlockInt a true s true s + fkmBlockInt a false s false s = 0 := by decide

private def blockCliffordSum (a b : Fin 5) (hi : Bool) (si : Fin 4) (hk : Bool) (sk : Fin 4) : ℤ :=
  let term (h : Bool) (s : Fin 4) : ℤ :=
    fkmBlockInt a hi si h s * fkmBlockInt b h s hk sk +
      fkmBlockInt b hi si h s * fkmBlockInt a h s hk sk
  (term true 0 + term true 1 + term true 2 + term true 3) +
    (term false 0 + term false 1 + term false 2 + term false 3)

private lemma blockCliffordSum_eq :
    ∀ (a b : Fin 5) (hi : Bool) (si : Fin 4) (hk : Bool) (sk : Fin 4),
      blockCliffordSum a b hi si hk sk =
        if a = b then (if hi = hk ∧ si = sk then 2 else 0) else 0 := by decide

/-- Five `16 × 16` integer symmetric Clifford matrices `P₀, ..., P₄` on `ℝ¹⁶ = ℝ⁸ × ℝ⁸`. -/
def fkmIntMat (a : Fin 5) (i j : Fin 16) : ℤ :=
  if blk16 i = blk16 j then
    fkmBlockInt a (half16 i) (slot16 i) (half16 j) (slot16 j)
  else 0

/-- Real-valued symmetric Clifford involution matrices `P_a` (`a : Fin 5`) on `ℝ¹⁶`. -/
def fkmMat (a : Fin 5) (i j : Fin 16) : ℝ := (fkmIntMat a i j : ℝ)

lemma fkmMat_symm (a : Fin 5) (i j : Fin 16) : fkmMat a i j = fkmMat a j i := by
  unfold fkmMat fkmIntMat
  by_cases hb : blk16 i = blk16 j
  · simp [hb, fkmBlockInt_symm a (half16 i) (slot16 i) (half16 j) (slot16 j)]
  · have hb' : blk16 j ≠ blk16 i := fun h => hb h.symm
    simp [hb, hb']

lemma fkmMat_trace (a : Fin 5) : (∑ i : Fin 16, fkmMat a i i) = 0 := by
  rw [sum_fin16_eq_triple]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun bl _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun s _ => ?_)
  rw [Fintype.sum_bool]
  unfold fkmMat fkmIntMat
  simp only [↓reduceIte, half16_mk16, slot16_mk16]
  exact_mod_cast fkmBlockInt_trace a s

/-- Exact Clifford anticommutation relation `P_a P_b + P_b P_a = 2 δ_{ab} I₁₆` on `ℝ¹⁶`. -/
theorem fkmMat_clifford (a b : Fin 5) (i k : Fin 16) :
    (∑ j : Fin 16, (fkmMat a i j * fkmMat b j k + fkmMat b i j * fkmMat a j k)) =
      if a = b then (if i = k then (2 : ℝ) else 0) else 0 := by
  rw [sum_fin16_eq_triple, Finset.sum_comm]
  by_cases hbk : blk16 i = blk16 k
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (blk16 i))]
    have hoff :
        ∑ bl ∈ Finset.univ.erase (blk16 i),
          ∑ h : Bool, ∑ s : Fin 4,
            (fkmMat a i (mk16 h bl s) * fkmMat b (mk16 h bl s) k +
              fkmMat b i (mk16 h bl s) * fkmMat a (mk16 h bl s) k) = 0 := by
      refine Finset.sum_eq_zero (fun bl hbl => Finset.sum_eq_zero (fun h _ =>
        Finset.sum_eq_zero (fun s _ => ?_)))
      have hne : blk16 i ≠ bl := (Finset.mem_erase.mp hbl).1.symm
      unfold fkmMat fkmIntMat
      simp [blk16_mk16, hne]
    rw [hoff, add_zero, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_four]
    unfold fkmMat fkmIntMat
    simp only [blk16_mk16, half16_mk16, slot16_mk16, hbk, ↓reduceIte]
    have hik_iff : (i = k) ↔ (half16 i = half16 k ∧ slot16 i = slot16 k) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hh, hs⟩
        rw [← mk16_eta i, ← mk16_eta k, hh, hbk, hs]
    have hblk := blockCliffordSum_eq a b (half16 i) (slot16 i) (half16 k) (slot16 k)
    unfold blockCliffordSum at hblk
    have hcast :
        (((fkmBlockInt a (half16 i) (slot16 i) true 0 * fkmBlockInt b true 0 (half16 k) (slot16 k) +
            fkmBlockInt b (half16 i) (slot16 i) true 0 * fkmBlockInt a true 0 (half16 k) (slot16 k) +
           (fkmBlockInt a (half16 i) (slot16 i) true 1 * fkmBlockInt b true 1 (half16 k) (slot16 k) +
            fkmBlockInt b (half16 i) (slot16 i) true 1 * fkmBlockInt a true 1 (half16 k) (slot16 k)) +
           (fkmBlockInt a (half16 i) (slot16 i) true 2 * fkmBlockInt b true 2 (half16 k) (slot16 k) +
            fkmBlockInt b (half16 i) (slot16 i) true 2 * fkmBlockInt a true 2 (half16 k) (slot16 k)) +
           (fkmBlockInt a (half16 i) (slot16 i) true 3 * fkmBlockInt b true 3 (half16 k) (slot16 k) +
            fkmBlockInt b (half16 i) (slot16 i) true 3 * fkmBlockInt a true 3 (half16 k) (slot16 k))) +
          (fkmBlockInt a (half16 i) (slot16 i) false 0 * fkmBlockInt b false 0 (half16 k) (slot16 k) +
            fkmBlockInt b (half16 i) (slot16 i) false 0 * fkmBlockInt a false 0 (half16 k) (slot16 k) +
           (fkmBlockInt a (half16 i) (slot16 i) false 1 * fkmBlockInt b false 1 (half16 k) (slot16 k) +
            fkmBlockInt b (half16 i) (slot16 i) false 1 * fkmBlockInt a false 1 (half16 k) (slot16 k)) +
           (fkmBlockInt a (half16 i) (slot16 i) false 2 * fkmBlockInt b false 2 (half16 k) (slot16 k) +
            fkmBlockInt b (half16 i) (slot16 i) false 2 * fkmBlockInt a false 2 (half16 k) (slot16 k)) +
           (fkmBlockInt a (half16 i) (slot16 i) false 3 * fkmBlockInt b false 3 (half16 k) (slot16 k) +
            fkmBlockInt b (half16 i) (slot16 i) false 3 * fkmBlockInt a false 3 (half16 k) (slot16 k)))) : ℝ) =
        if a = b then (if half16 i = half16 k ∧ slot16 i = slot16 k then (2 : ℝ) else 0) else 0 := by
      exact_mod_cast hblk
    by_cases hab : a = b
    · subst hab
      by_cases hik : i = k
      · simp [hik] at hcast ⊢
        linarith
      · have hnpair : ¬ (half16 i = half16 k ∧ slot16 i = slot16 k) := fun h => hik (hik_iff.mpr h)
        simp [hik, hnpair] at hcast ⊢
        linarith
    · simp [hab] at hcast ⊢
      linarith
  · have hik : i ≠ k := fun h => hbk (h ▸ rfl)
    simp only [hik, ite_false, ite_self]
    refine Finset.sum_eq_zero (fun bl _ => Finset.sum_eq_zero (fun h _ =>
      Finset.sum_eq_zero (fun s _ => ?_)))
    unfold fkmMat fkmIntMat
    simp only [blk16_mk16]
    by_cases hbi : blk16 i = bl
    · have hbk' : bl ≠ blk16 k := fun h => hbk (hbi.trans h)
      simp [hbi, hbk']
    · simp [hbi]

/-! ## Section 2: Quadratic/Quartic `C³` Combinators & `fkmDefiningFunction3` -/

/-- Matrix-vector product `(M x)_i = ∑ j, M i j * x j`. -/
def fkmVec (a : Fin 5) (x : Fin 16 → ℝ) (i : Fin 16) : ℝ :=
  ∑ j : Fin 16, fkmMat a i j * x j

/-- Quadratic form `q_a(x) = ⟨P_a x, x⟩ = ∑ i, ∑ j, x_i (P_a)_{ij} x_j`. -/
def fkmQuad (a : Fin 5) (x : Fin 16 → ℝ) : ℝ :=
  ∑ i : Fin 16, x i * fkmVec a x i

lemma fkmVec_inner (a b : Fin 5) (x : Fin 16 → ℝ) :
    (∑ i : Fin 16, fkmVec a x i * fkmVec b x i) =
      if a = b then vecNormSq x else 0 := by
  have hsym :
      2 * (∑ i : Fin 16, fkmVec a x i * fkmVec b x i) =
        ∑ j : Fin 16, ∑ k : Fin 16,
          x j * (∑ i : Fin 16, (fkmMat a j i * fkmMat b i k + fkmMat b j i * fkmMat a i k)) * x k := by
    unfold fkmVec
    have hexp : ∀ (c d : Fin 5),
        (∑ i : Fin 16, (∑ j : Fin 16, fkmMat c i j * x j) * (∑ k : Fin 16, fkmMat d i k * x k)) =
          ∑ j : Fin 16, ∑ k : Fin 16, x j * (∑ i : Fin 16, fkmMat c j i * fkmMat d i k) * x k := by
      intro c d
      have lhs_eq :
          (∑ i : Fin 16, (∑ j : Fin 16, fkmMat c i j * x j) * (∑ k : Fin 16, fkmMat d i k * x k)) =
            ∑ i : Fin 16, ∑ j : Fin 16, ∑ k : Fin 16, (fkmMat c i j * x j) * (fkmMat d i k * x k) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
      rw [lhs_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [fkmMat_symm c i j]; ring
    have hcomm :
        (∑ i : Fin 16, (∑ j : Fin 16, fkmMat a i j * x j) * (∑ k : Fin 16, fkmMat b i k * x k)) =
          ∑ i : Fin 16, (∑ j : Fin 16, fkmMat b i j * x j) * (∑ k : Fin 16, fkmMat a i k * x k) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have h1 := hexp a b
    have h2 := hcomm.trans (hexp b a)
    have hadd :
        2 * (∑ i : Fin 16, (∑ j : Fin 16, fkmMat a i j * x j) * (∑ k : Fin 16, fkmMat b i k * x k)) =
          (∑ j : Fin 16, ∑ k : Fin 16, x j * (∑ i : Fin 16, fkmMat a j i * fkmMat b i k) * x k) +
            (∑ j : Fin 16, ∑ k : Fin 16, x j * (∑ i : Fin 16, fkmMat b j i * fkmMat a i k) * x k) := by
      linarith [h1, h2]
    rw [hadd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_add_distrib]; ring
  simp_rw [fkmMat_clifford a b] at hsym
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte] at hsym ⊢
    have hrhs :
        (∑ j : Fin 16, ∑ k : Fin 16, x j * (if j = k then (2 : ℝ) else 0) * x k) =
          2 * vecNormSq x := by
      unfold vecNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hoff : ∑ k ∈ Finset.univ.erase j, x j * (if j = k then (2 : ℝ) else 0) * x k = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm])
      rw [hoff, add_zero]; simp; ring
    linarith
  · simp only [hab, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero] at hsym ⊢
    linarith

/-- Any symmetric matrix `M : Fin d → Fin d → ℝ` defines a quadratic `ThriceDiffAmbientFunction d`
`Q(x) = ∑ i, ∑ j, x i * M i j * x j` with `third ≡ 0`. -/
def symmQuadThriceDiff {d : ℕ} (M : Fin d → Fin d → ℝ)
    (hSym : ∀ i j : Fin d, M i j = M j i) : ThriceDiffAmbientFunction d where
  val := fun x => ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j
  grad := fun x i => 2 * ∑ j : Fin d, M i j * x j
  hess := fun _ i j => 2 * M i j
  third := fun _ _ _ _ => 0
  grad_continuous :=
    continuous_pi (fun i =>
      continuous_const.mul
        (continuous_finsetSum Finset.univ (fun j _ => continuous_const.mul (continuous_apply j))))
  hess_continuous := continuous_const
  hess_symm := fun _ i j => by rw [hSym i j]
  third_continuous := continuous_const
  third_symm_last := fun _ _ _ _ => rfl
  hasDerivAt_val := fun x v => by
    have hpt : ∀ i j : Fin d,
        HasDerivAt (fun t : ℝ => (x i + t * v i) * M i j * (x j + t * v j))
          (v i * M i j * x j + x i * M i j * v j) 0 := by
      intro i j
      have hi : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 :=
        ((hasDerivAt_const (0 : ℝ) (x i)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (v i))).congr_deriv (by ring)
      have hj : HasDerivAt (fun t : ℝ => x j + t * v j) (v j) 0 :=
        ((hasDerivAt_const (0 : ℝ) (x j)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (v j))).congr_deriv (by ring)
      exact ((hi.mul_const (M i j)).mul hj).congr_deriv (by simp)
    have hd := HasDerivAt.sum (u := (Finset.univ : Finset (Fin d))) (fun i _ =>
      HasDerivAt.sum (u := (Finset.univ : Finset (Fin d))) (fun j _ => hpt i j))
    have hfn :
        (∑ i ∈ (Finset.univ : Finset (Fin d)),
          ∑ j ∈ (Finset.univ : Finset (Fin d)),
            fun t : ℝ => (x i + t * v i) * M i j * (x j + t * v j)) =
        (fun t : ℝ => ∑ i : Fin d, ∑ j : Fin d, (x i + t * v i) * M i j * (x j + t * v j)) := by
      funext t; simp
    rw [hfn] at hd
    refine hd.congr_deriv ?_
    simp_rw [Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin d, ∑ j : Fin d, x i * M i j * v j) =
          ∑ i : Fin d, ∑ j : Fin d, v i * M i j * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hSym j i]; ring
    rw [hswap]
    have h2 :
        (∑ i : Fin d, (2 * ∑ j : Fin d, M i j * x j) * v i) =
          (∑ i : Fin d, ∑ j : Fin d, v i * M i j * x j) +
            (∑ i : Fin d, ∑ j : Fin d, v i * M i j * x j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    exact h2.symm
  hasDerivAt_grad := fun x v i => by
    have hpt : ∀ j : Fin d,
        HasDerivAt (fun t : ℝ => M i j * (x j + t * v j)) (M i j * v j) 0 := by
      intro j
      have hj : HasDerivAt (fun t : ℝ => x j + t * v j) (v j) 0 :=
        ((hasDerivAt_const (0 : ℝ) (x j)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (v j))).congr_deriv (by ring)
      exact (hj.const_mul (M i j)).congr_deriv (by ring)
    have hd := (HasDerivAt.sum (u := (Finset.univ : Finset (Fin d))) (fun j _ => hpt j)).const_mul 2
    have hfn :
        (fun x_1 : ℝ => 2 * (∑ j ∈ (Finset.univ : Finset (Fin d)), fun t : ℝ => M i j * (x j + t * v j)) x_1) =
          (fun t : ℝ => 2 * ∑ j : Fin d, M i j * (x j + t * v j)) := by
      funext t; simp
    rw [hfn] at hd
    refine hd.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  hasDerivAt_hess := fun _ _ i j => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) (2 * M i j)

/-- Square `(Q.val x)²` of a `ThriceDiffAmbientFunction d` whose third partials vanish (`Q.third ≡ 0`). -/
def sqOfZeroThirdThriceDiff {d : ℕ} (Q : ThriceDiffAmbientFunction d)
    (hZero3 : ∀ x i j k, Q.third x i j k = 0) : ThriceDiffAmbientFunction d where
  val := fun x => (Q.val x) ^ 2
  grad := fun x i => 2 * Q.val x * Q.grad x i
  hess := fun x i j => 2 * Q.grad x i * Q.grad x j + 2 * Q.val x * Q.hess x i j
  third := fun x i j k =>
    2 * Q.hess x i k * Q.grad x j +
      2 * Q.grad x i * Q.hess x j k +
      2 * Q.grad x k * Q.hess x i j
  grad_continuous :=
    continuous_pi (fun i =>
      (continuous_const.mul Q.toTwiceDiffAmbientFunction.continuous_val).mul
        ((continuous_apply i).comp Q.grad_continuous))
  hess_continuous :=
    continuous_pi (fun i => continuous_pi (fun j =>
      ((continuous_const.mul ((continuous_apply i).comp Q.grad_continuous)).mul
        ((continuous_apply j).comp Q.grad_continuous)).add
      ((continuous_const.mul Q.toTwiceDiffAmbientFunction.continuous_val).mul
        ((continuous_apply j).comp ((continuous_apply i).comp Q.hess_continuous)))))
  hess_symm := fun x i j => by rw [Q.hess_symm x i j]; ring
  third_continuous :=
    continuous_pi (fun i => continuous_pi (fun j => continuous_pi (fun k =>
      (((continuous_const.mul ((continuous_apply k).comp ((continuous_apply i).comp Q.hess_continuous))).mul
          ((continuous_apply j).comp Q.grad_continuous)).add
        ((continuous_const.mul ((continuous_apply i).comp Q.grad_continuous)).mul
          ((continuous_apply k).comp ((continuous_apply j).comp Q.hess_continuous)))).add
        ((continuous_const.mul ((continuous_apply k).comp Q.grad_continuous)).mul
          ((continuous_apply j).comp ((continuous_apply i).comp Q.hess_continuous))))))
  third_symm_last := fun x i j k => by
    rw [Q.hess_symm x j k, Q.hess_symm x k j]; ring
  hasDerivAt_val := fun x v => by
    have h0 : Q.val (fun k => x k + (0 : ℝ) * v k) = Q.val x := by congr 1; funext k; simp
    have hd := (Q.hasDerivAt_val x v).pow 2
    refine hd.congr_deriv ?_
    rw [h0, Nat.cast_ofNat, (by rfl : 2 - 1 = 1), pow_one, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  hasDerivAt_grad := fun x v i => by
    have h0v : Q.val (fun k => x k + (0 : ℝ) * v k) = Q.val x := by congr 1; funext k; simp
    have h0g : Q.grad (fun k => x k + (0 : ℝ) * v k) i = Q.grad x i := by congr 1; funext k; simp
    have hv := Q.hasDerivAt_val x v
    have hg := Q.hasDerivAt_grad x v i
    have hd := (hv.const_mul 2).mul hg
    refine hd.congr_deriv ?_
    rw [h0v, h0g]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  hasDerivAt_hess := fun x v i j => by
    have h0v : Q.val (fun k => x k + (0 : ℝ) * v k) = Q.val x := by congr 1; funext k; simp
    have h0gi : Q.grad (fun k => x k + (0 : ℝ) * v k) i = Q.grad x i := by congr 1; funext k; simp
    have h0gj : Q.grad (fun k => x k + (0 : ℝ) * v k) j = Q.grad x j := by congr 1; funext k; simp
    have h0h : Q.hess (fun k => x k + (0 : ℝ) * v k) i j = Q.hess x i j := by congr 1; funext k; simp
    have hv := Q.hasDerivAt_val x v
    have hgi := Q.hasDerivAt_grad x v i
    have hgj := Q.hasDerivAt_grad x v j
    have hh : HasDerivAt (fun t : ℝ => Q.hess (fun k => x k + t * v k) i j) 0 0 := by
      have h1 := Q.hasDerivAt_hess x v i j
      simpa [hZero3 x i j] using h1
    have hd := ((hgi.const_mul 2).mul hgj).add ((hv.const_mul 2).mul hh)
    refine hd.congr_deriv ?_
    rw [h0v, h0gi, h0gj, h0h]
    simp_rw [mul_zero, add_zero, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Linear combination `α F - β ∑_{a : Fin 5} G_a` of `ThriceDiffAmbientFunction d` objects. -/
def linCombFiveThriceDiff {d : ℕ} (α β : ℝ)
    (F : ThriceDiffAmbientFunction d) (G : Fin 5 → ThriceDiffAmbientFunction d) :
    ThriceDiffAmbientFunction d where
  val := fun x => α * F.val x - β * ∑ a : Fin 5, (G a).val x
  grad := fun x i => α * F.grad x i - β * ∑ a : Fin 5, (G a).grad x i
  hess := fun x i j => α * F.hess x i j - β * ∑ a : Fin 5, (G a).hess x i j
  third := fun x i j k => α * F.third x i j k - β * ∑ a : Fin 5, (G a).third x i j k
  grad_continuous :=
    continuous_pi (fun i =>
      (continuous_const.mul ((continuous_apply i).comp F.grad_continuous)).sub
        (continuous_const.mul
          (continuous_finsetSum Finset.univ (fun a _ =>
            (continuous_apply i).comp (G a).grad_continuous))))
  hess_continuous :=
    continuous_pi (fun i => continuous_pi (fun j =>
      (continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp F.hess_continuous))).sub
        (continuous_const.mul
          (continuous_finsetSum Finset.univ (fun a _ =>
            (continuous_apply j).comp ((continuous_apply i).comp (G a).hess_continuous))))))
  hess_symm := fun x i j => by
    rw [F.hess_symm x i j]
    congr 2; exact Finset.sum_congr rfl (fun a _ => (G a).hess_symm x i j)
  third_continuous :=
    continuous_pi (fun i => continuous_pi (fun j => continuous_pi (fun k =>
      (continuous_const.mul
        ((continuous_apply k).comp ((continuous_apply j).comp ((continuous_apply i).comp F.third_continuous)))).sub
        (continuous_const.mul
          (continuous_finsetSum Finset.univ (fun a _ =>
            (continuous_apply k).comp ((continuous_apply j).comp
              ((continuous_apply i).comp (G a).third_continuous))))))))
  third_symm_last := fun x i j k => by
    rw [F.third_symm_last x i j k]
    congr 2; exact Finset.sum_congr rfl (fun a _ => (G a).third_symm_last x i j k)
  hasDerivAt_val := fun x v => by
    have hF := (F.hasDerivAt_val x v).const_mul α
    have hG : HasDerivAt (fun t : ℝ => ∑ a : Fin 5, (G a).val (fun i => x i + t * v i))
        (∑ a : Fin 5, ∑ i : Fin d, (G a).grad x i * v i) 0 := by
      have h0 := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 5)))
        (fun a _ => (G a).hasDerivAt_val x v)
      have hfn : (∑ a ∈ (Finset.univ : Finset (Fin 5)), fun s : ℝ => (G a).val (fun i => x i + s * v i)) =
          (fun t : ℝ => ∑ a : Fin 5, (G a).val (fun i => x i + t * v i)) := by funext t; simp
      rwa [hfn] at h0
    have hd := hF.sub (hG.const_mul β)
    refine hd.congr_deriv ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun _ _ => by ring)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  hasDerivAt_grad := fun x v i => by
    have hF := (F.hasDerivAt_grad x v i).const_mul α
    have hG : HasDerivAt (fun t : ℝ => ∑ a : Fin 5, (G a).grad (fun j => x j + t * v j) i)
        (∑ a : Fin 5, ∑ j : Fin d, (G a).hess x i j * v j) 0 := by
      have h0 := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 5)))
        (fun a _ => (G a).hasDerivAt_grad x v i)
      have hfn : (∑ a ∈ (Finset.univ : Finset (Fin 5)), fun s : ℝ => (G a).grad (fun j => x j + s * v j) i) =
          (fun t : ℝ => ∑ a : Fin 5, (G a).grad (fun j => x j + t * v j) i) := by funext t; simp
      rwa [hfn] at h0
    have hd := hF.sub (hG.const_mul β)
    refine hd.congr_deriv ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun _ _ => by ring)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  hasDerivAt_hess := fun x v i j => by
    have hF := (F.hasDerivAt_hess x v i j).const_mul α
    have hG : HasDerivAt (fun t : ℝ => ∑ a : Fin 5, (G a).hess (fun k => x k + t * v k) i j)
        (∑ a : Fin 5, ∑ k : Fin d, (G a).third x i j k * v k) 0 := by
      have h0 := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 5)))
        (fun a _ => (G a).hasDerivAt_hess x v i j)
      have hfn : (∑ a ∈ (Finset.univ : Finset (Fin 5)), fun s : ℝ => (G a).hess (fun k => x k + s * v k) i j) =
          (fun t : ℝ => ∑ a : Fin 5, (G a).hess (fun k => x k + t * v k) i j) := by funext t; simp
      rwa [hfn] at h0
    have hd := hF.sub (hG.const_mul β)
    refine hd.congr_deriv ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun _ _ => by ring)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- `C³` ambient defining polynomial `Φ(x) = (8 / 7) ‖x‖⁴ - 2 ∑_{a : Fin 5} ⟨P_a x, x⟩²`
for the 14-dimensional quartic Ferus-Karcher-Münzner minimal hypersurface `M¹⁴ ⊂ S¹⁵ ⊂ ℝ¹⁶`. -/
noncomputable def fkmDefiningFunction3 : ThriceDiffAmbientFunction 16 :=
  linCombFiveThriceDiff (8 / 7 : ℝ) 2
    (sqOfZeroThirdThriceDiff
      (symmQuadThriceDiff (fun i j : Fin 16 => if i = j then (1 : ℝ) else 0)
        (fun i j => by by_cases h : i = j <;> simp [h, eq_comm]))
      (fun _ _ _ _ => rfl))
    (fun a =>
      sqOfZeroThirdThriceDiff
        (symmQuadThriceDiff (fkmMat a) (fkmMat_symm a))
        (fun _ _ _ _ => rfl))

/-- Underlying `C²` ambient defining polynomial of `M¹⁴ ⊂ S¹⁵`. -/
noncomputable def fkmDefiningFunction : TwiceDiffAmbientFunction 16 :=
  fkmDefiningFunction3.toTwiceDiffAmbientFunction

lemma fkmDefiningFunction_val (x : Fin 16 → ℝ) :
    fkmDefiningFunction.val x =
      (8 / 7 : ℝ) * (vecNormSq x) ^ 2 - 2 * ∑ a : Fin 5, (fkmQuad a x) ^ 2 := by
  dsimp [fkmDefiningFunction, fkmDefiningFunction3, linCombFiveThriceDiff,
    sqOfZeroThirdThriceDiff, symmQuadThriceDiff]
  have h1 : (∑ i : Fin 16, ∑ j : Fin 16, x i * (if i = j then (1 : ℝ) else 0) * x j) = vecNormSq x := by
    unfold vecNormSq
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, x i * (if i = j then (1 : ℝ) else 0) * x j = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm])
    rw [hoff, add_zero]; simp; ring
  have h2 : ∀ a : Fin 5,
      (∑ i : Fin 16, ∑ j : Fin 16, x i * fkmMat a i j * x j) = fkmQuad a x := by
    intro a; unfold fkmQuad fkmVec
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h1]
  congr 2; exact Finset.sum_congr rfl (fun a _ => by rw [h2 a])

lemma fkmDefiningFunction_grad (x : Fin 16 → ℝ) (i : Fin 16) :
    fkmDefiningFunction.grad x i =
      (32 / 7 : ℝ) * vecNormSq x * x i - 8 * ∑ a : Fin 5, fkmQuad a x * fkmVec a x i := by
  dsimp [fkmDefiningFunction, fkmDefiningFunction3, linCombFiveThriceDiff,
    sqOfZeroThirdThriceDiff, symmQuadThriceDiff]
  have h1 : (∑ k : Fin 16, ∑ j : Fin 16, x k * (if k = j then (1 : ℝ) else 0) * x j) = vecNormSq x := by
    unfold vecNormSq
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hoff : ∑ j ∈ Finset.univ.erase k, x k * (if k = j then (1 : ℝ) else 0) * x j = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm])
    rw [hoff, add_zero]; simp; ring
  have h1g : (∑ j : Fin 16, (if i = j then (1 : ℝ) else 0) * x j) = x i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else 0) * x j = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm])
    rw [hoff, add_zero]; simp
  have h2 : ∀ a : Fin 5,
      (∑ k : Fin 16, ∑ j : Fin 16, x k * fkmMat a k j * x j) = fkmQuad a x := by
    intro a; unfold fkmQuad fkmVec
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h1, h1g]
  have hsum :
      (∑ a : Fin 5,
        2 * (∑ k : Fin 16, ∑ j : Fin 16, x k * fkmMat a k j * x j) *
          (2 * ∑ j : Fin 16, fkmMat a i j * x j)) =
      4 * ∑ a : Fin 5, fkmQuad a x * fkmVec a x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [h2 a]; unfold fkmVec; ring
  rw [hsum]; ring

lemma fkmDefiningFunction_hess (x : Fin 16 → ℝ) (i j : Fin 16) :
    fkmDefiningFunction.hess x i j =
      (32 / 7 : ℝ) * vecNormSq x * (if i = j then 1 else 0) +
        (64 / 7 : ℝ) * x i * x j -
        8 * (∑ a : Fin 5, fkmQuad a x * fkmMat a i j) -
        16 * (∑ a : Fin 5, fkmVec a x i * fkmVec a x j) := by
  dsimp [fkmDefiningFunction, fkmDefiningFunction3, linCombFiveThriceDiff,
    sqOfZeroThirdThriceDiff, symmQuadThriceDiff]
  have h1 : (∑ k : Fin 16, ∑ l : Fin 16, x k * (if k = l then (1 : ℝ) else 0) * x l) = vecNormSq x := by
    unfold vecNormSq
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hoff : ∑ l ∈ Finset.univ.erase k, x k * (if k = l then (1 : ℝ) else 0) * x l = 0 :=
      Finset.sum_eq_zero (fun l hl => by simp [(Finset.ne_of_mem_erase hl).symm])
    rw [hoff, add_zero]; simp; ring
  have h1g : ∀ k : Fin 16, (∑ l : Fin 16, (if k = l then (1 : ℝ) else 0) * x l) = x k := by
    intro k
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hoff : ∑ l ∈ Finset.univ.erase k, (if k = l then (1 : ℝ) else 0) * x l = 0 :=
      Finset.sum_eq_zero (fun l hl => by simp [(Finset.ne_of_mem_erase hl).symm])
    rw [hoff, add_zero]; simp
  have h2 : ∀ a : Fin 5,
      (∑ k : Fin 16, ∑ l : Fin 16, x k * fkmMat a k l * x l) = fkmQuad a x := by
    intro a; unfold fkmQuad fkmVec
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h1, h1g i, h1g j]
  have hsum :
      (∑ a : Fin 5,
        (2 * (2 * ∑ l : Fin 16, fkmMat a i l * x l) * (2 * ∑ l : Fin 16, fkmMat a j l * x l) +
          2 * (∑ k : Fin 16, ∑ l : Fin 16, x k * fkmMat a k l * x l) * (2 * fkmMat a i j))) =
      8 * (∑ a : Fin 5, fkmVec a x i * fkmVec a x j) +
        4 * (∑ a : Fin 5, fkmQuad a x * fkmMat a i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [h2 a]; unfold fkmVec; ring
  rw [hsum]; ring

/-! ## Section 3: Regularity, Minimality, and Connectedness of `fkmMinimalHypersurface14` -/

lemma fkm_quad_sum_sq {x : Fin 16 → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : fkmDefiningFunction.val x = 0) :
    (∑ a : Fin 5, (fkmQuad a x) ^ 2) = (4 / 7 : ℝ) := by
  rw [fkmDefiningFunction_val, hx1] at hx0
  linarith

lemma fkm_grad_dot_self {x : Fin 16 → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : fkmDefiningFunction.val x = 0) :
    (∑ i : Fin 16, fkmDefiningFunction.grad x i * x i) = 0 := by
  have hq := fkm_quad_sum_sq hx1 hx0
  have hpt : ∀ i : Fin 16,
      fkmDefiningFunction.grad x i * x i =
        (32 / 7 : ℝ) * (x i) ^ 2 - 8 * ∑ a : Fin 5, fkmQuad a x * (x i * fkmVec a x i) := by
    intro i
    rw [fkmDefiningFunction_grad, hx1]
    have hs : (∑ a : Fin 5, fkmQuad a x * fkmVec a x i) * x i =
        ∑ a : Fin 5, fkmQuad a x * (x i * fkmVec a x i) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    linarith
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (32 / 7 : ℝ) * vecNormSq x -
    8 * (∑ i : Fin 16, ∑ a : Fin 5, fkmQuad a x * (x i * fkmVec a x i)) = 0
  rw [Finset.sum_comm]
  have hinner :
      (∑ a : Fin 5, ∑ i : Fin 16, fkmQuad a x * (x i * fkmVec a x i)) =
        ∑ a : Fin 5, (fkmQuad a x) ^ 2 := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum]; unfold fkmQuad; ring
  rw [hinner, hx1, hq]; ring

lemma fkm_sphereGradientVec_eq {x : Fin 16 → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : fkmDefiningFunction.val x = 0) (i : Fin 16) :
    sphereGradientVec fkmDefiningFunction x i = fkmDefiningFunction.grad x i := by
  unfold sphereGradientVec
  rw [fkm_grad_dot_self hx1 hx0, zero_mul, sub_zero]

/-- Auxiliary symmetric matrix `R_x = ∑_{a : Fin 5} q_a(x) P_a` on `ℝ¹⁶`. -/
def fkmRMat (x : Fin 16 → ℝ) (i j : Fin 16) : ℝ :=
  ∑ a : Fin 5, fkmQuad a x * fkmMat a i j

def fkmRVec (x w : Fin 16 → ℝ) (i : Fin 16) : ℝ :=
  ∑ j : Fin 16, fkmRMat x i j * w j

lemma fkmRMat_symm (x : Fin 16 → ℝ) (i j : Fin 16) :
    fkmRMat x i j = fkmRMat x j i :=
  Finset.sum_congr rfl (fun a _ => by rw [fkmMat_symm a i j])

lemma fkmRMat_trace (x : Fin 16 → ℝ) :
    (∑ i : Fin 16, fkmRMat x i i) = 0 := by
  unfold fkmRMat; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [← Finset.mul_sum, fkmMat_trace a, mul_zero]

lemma fkmRVec_eq_sum (x w : Fin 16 → ℝ) (i : Fin 16) :
    fkmRVec x w i = ∑ a : Fin 5, fkmQuad a x * fkmVec a w i := by
  unfold fkmRVec fkmRMat fkmVec
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma fkmRMat_sq (x : Fin 16 → ℝ) (i k : Fin 16) :
    (∑ j : Fin 16, fkmRMat x i j * fkmRMat x j k) =
      (∑ a : Fin 5, (fkmQuad a x) ^ 2) * (if i = k then 1 else 0) := by
  have hexp :
      (∑ j : Fin 16, fkmRMat x i j * fkmRMat x j k) =
        ∑ a : Fin 5, ∑ b : Fin 5,
          fkmQuad a x * fkmQuad b x * (∑ j : Fin 16, fkmMat a i j * fkmMat b j k) := by
    unfold fkmRMat
    have h1 : ∀ j : Fin 16,
        (∑ a : Fin 5, fkmQuad a x * fkmMat a i j) * (∑ b : Fin 5, fkmQuad b x * fkmMat b j k) =
          ∑ a : Fin 5, ∑ b : Fin 5, fkmQuad a x * fkmQuad b x * (fkmMat a i j * fkmMat b j k) := by
      intro j; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_); rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => by rw [Finset.mul_sum])
  have hswap :
      (∑ a : Fin 5, ∑ b : Fin 5,
        fkmQuad a x * fkmQuad b x * (∑ j : Fin 16, fkmMat a i j * fkmMat b j k)) =
      ∑ a : Fin 5, ∑ b : Fin 5,
        fkmQuad a x * fkmQuad b x * (∑ j : Fin 16, fkmMat b i j * fkmMat a j k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have h2 :
      2 * (∑ j : Fin 16, fkmRMat x i j * fkmRMat x j k) =
        ∑ a : Fin 5, ∑ b : Fin 5,
          fkmQuad a x * fkmQuad b x *
            (∑ j : Fin 16, (fkmMat a i j * fkmMat b j k + fkmMat b i j * fkmMat a j k)) := by
    have hsum2 :
        2 * (∑ j : Fin 16, fkmRMat x i j * fkmRMat x j k) =
          (∑ a : Fin 5, ∑ b : Fin 5, fkmQuad a x * fkmQuad b x * (∑ j : Fin 16, fkmMat a i j * fkmMat b j k)) +
          (∑ a : Fin 5, ∑ b : Fin 5, fkmQuad a x * fkmQuad b x * (∑ j : Fin 16, fkmMat b i j * fkmMat a j k)) := by
      linarith [hexp, hswap]
    rw [hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_); rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_); rw [Finset.sum_add_distrib]; ring
  simp_rw [fkmMat_clifford] at h2
  have hrhs :
      (∑ a : Fin 5, ∑ b : Fin 5,
        fkmQuad a x * fkmQuad b x * (if a = b then (if i = k then (2 : ℝ) else 0) else 0)) =
      2 * ((∑ a : Fin 5, (fkmQuad a x) ^ 2) * (if i = k then 1 else 0)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hoff : ∑ b ∈ Finset.univ.erase a,
        fkmQuad a x * fkmQuad b x * (if a = b then (if i = k then (2 : ℝ) else 0) else 0) = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [(Finset.ne_of_mem_erase hb).symm])
    rw [hoff, add_zero]; simp; split_ifs <;> ring
  linarith

lemma fkmRVec_normSq (x w : Fin 16 → ℝ) :
    vecNormSq (fkmRVec x w) = (∑ a : Fin 5, (fkmQuad a x) ^ 2) * vecNormSq w := by
  unfold vecNormSq fkmRVec
  have h1 :
      (∑ i : Fin 16, (∑ j : Fin 16, fkmRMat x i j * w j) ^ 2) =
        ∑ j : Fin 16, ∑ k : Fin 16, w j * (∑ i : Fin 16, fkmRMat x j i * fkmRMat x i k) * w k := by
    have hexp : ∀ i : Fin 16,
        (∑ j : Fin 16, fkmRMat x i j * w j) ^ 2 =
          ∑ j : Fin 16, ∑ k : Fin 16, (fkmRMat x i j * w j) * (fkmRMat x i k * w k) := by
      intro i; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [fkmRMat_symm x i j]; ring
  rw [h1]; simp_rw [fkmRMat_sq]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hoff : ∑ k ∈ Finset.univ.erase j,
      w j * ((∑ a : Fin 5, (fkmQuad a x) ^ 2) * (if j = k then 1 else 0)) * w k = 0 :=
    Finset.sum_eq_zero (fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm])
  rw [hoff, add_zero]; simp; ring

theorem fkm_sphereGradientVec_normSq {x : Fin 16 → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : fkmDefiningFunction.val x = 0) :
    vecNormSq (sphereGradientVec fkmDefiningFunction x) = (768 / 49 : ℝ) := by
  have hq := fkm_quad_sum_sq hx1 hx0
  have hpt : ∀ i : Fin 16,
      sphereGradientVec fkmDefiningFunction x i = (32 / 7 : ℝ) * x i - 8 * fkmRVec x x i := by
    intro i; rw [fkm_sphereGradientVec_eq hx1 hx0 i, fkmDefiningFunction_grad, hx1, fkmRVec_eq_sum]; ring
  have hsq :
      vecNormSq (sphereGradientVec fkmDefiningFunction x) =
        (1024 / 49 : ℝ) * vecNormSq x - (512 / 7 : ℝ) * (∑ i : Fin 16, x i * fkmRVec x x i) +
          64 * vecNormSq (fkmRVec x x) := by
    unfold vecNormSq
    have hp : ∀ i : Fin 16,
        (sphereGradientVec fkmDefiningFunction x i) ^ 2 =
          (1024 / 49 : ℝ) * (x i) ^ 2 - (512 / 7 : ℝ) * (x i * fkmRVec x x i) +
            64 * (fkmRVec x x i) ^ 2 := fun i => by rw [hpt i]; ring
    simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdot : (∑ i : Fin 16, x i * fkmRVec x x i) = (4 / 7 : ℝ) := by
    have hp : ∀ i : Fin 16, x i * fkmRVec x x i = ∑ a : Fin 5, fkmQuad a x * (x i * fkmVec a x i) := by
      intro i; rw [fkmRVec_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [hp]; rw [Finset.sum_comm]
    have ha : (∑ a : Fin 5, ∑ i : Fin 16, fkmQuad a x * (x i * fkmVec a x i)) =
        ∑ a : Fin 5, (fkmQuad a x) ^ 2 := by
      refine Finset.sum_congr rfl (fun a _ => ?_); rw [← Finset.mul_sum]; unfold fkmQuad; ring
    rw [ha, hq]
  rw [hsq, hx1, hdot, fkmRVec_normSq, hx1, hq]; ring

theorem fkm_scaledMeanCurvature_zero {x : Fin 16 → ℝ}
    (hx1 : vecNormSq x = 1) (hx0 : fkmDefiningFunction.val x = 0) :
    scaledMeanCurvatureExpr (m := 14) fkmDefiningFunction x = 0 := by
  have hq := fkm_quad_sum_sq hx1 hx0
  have hgx := fkm_grad_dot_self hx1 hx0
  have hG2 := fkm_sphereGradientVec_normSq hx1 hx0
  have htr : (∑ i : Fin 16, fkmDefiningFunction.hess x i i) = (16 / 7 : ℝ) := by
    have hp : ∀ i : Fin 16,
        fkmDefiningFunction.hess x i i =
          (32 / 7 : ℝ) + (64 / 7 : ℝ) * (x i) ^ 2 - 8 * fkmRMat x i i -
            16 * ∑ a : Fin 5, (fkmVec a x i) ^ 2 := by
      intro i; rw [fkmDefiningFunction_hess, hx1]; unfold fkmRMat
      simp only [↓reduceIte, mul_one]
      have hsqa : (∑ a : Fin 5, fkmVec a x i * fkmVec a x i) = ∑ a : Fin 5, (fkmVec a x i) ^ 2 :=
        Finset.sum_congr rfl (fun _ _ => (sq _).symm)
      rw [hsqa]; ring
    simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc : (∑ _i : Fin 16, (32 / 7 : ℝ)) = 16 * (32 / 7 : ℝ) := by simp
    have hv : (∑ i : Fin 16, ∑ a : Fin 5, (fkmVec a x i) ^ 2) = 5 := by
      rw [Finset.sum_comm]
      have ha : ∀ a : Fin 5, (∑ i : Fin 16, (fkmVec a x i) ^ 2) = 1 := by
        intro a; have h1 := fkmVec_inner a a x; simp only [↓reduceIte, hx1] at h1; simpa [sq] using h1
      simp_rw [ha]; simp
    change (∑ _i : Fin 16, (32 / 7 : ℝ)) + (64 / 7 : ℝ) * vecNormSq x -
      8 * (∑ i : Fin 16, fkmRMat x i i) - 16 * (∑ i : Fin 16, ∑ a : Fin 5, (fkmVec a x i) ^ 2) = _
    rw [hc, hx1, fkmRMat_trace, hv]; ring
  have hquad_hess :
      ∀ w : Fin 16 → ℝ,
        (∑ i : Fin 16, ∑ j : Fin 16, w i * fkmDefiningFunction.hess x i j * w j) =
          (32 / 7 : ℝ) * vecNormSq w + (64 / 7 : ℝ) * (∑ i : Fin 16, x i * w i) ^ 2 -
            8 * (∑ i : Fin 16, w i * fkmRVec x w i) -
            16 * (∑ a : Fin 5, (∑ i : Fin 16, fkmVec a x i * w i) ^ 2) := by
    intro w
    have hp : ∀ i j : Fin 16,
        w i * fkmDefiningFunction.hess x i j * w j =
          ((32 / 7 : ℝ) * (w i * (if i = j then 1 else 0) * w j) +
            (64 / 7 : ℝ) * ((x i * w i) * (x j * w j))) -
            (8 * (w i * (fkmRMat x i j * w j)) +
            16 * (∑ a : Fin 5, (fkmVec a x i * w i) * (fkmVec a x j * w j))) := by
      intro i j; rw [fkmDefiningFunction_hess, hx1]; unfold fkmRMat
      have hM : w i * (16 * ∑ a : Fin 5, fkmVec a x i * fkmVec a x j) * w j =
          16 * ∑ a : Fin 5, (fkmVec a x i * w i) * (fkmVec a x j * w j) := by
        calc w i * (16 * ∑ a : Fin 5, fkmVec a x i * fkmVec a x j) * w j
            = 16 * (w i * (∑ a : Fin 5, fkmVec a x i * fkmVec a x j) * w j) := by ring
          _ = 16 * ∑ a : Fin 5, (fkmVec a x i * w i) * (fkmVec a x j * w j) := by
              congr 1; rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hR : w i * (8 * ∑ a : Fin 5, fkmQuad a x * fkmMat a i j) * w j =
          8 * (w i * ((∑ a : Fin 5, fkmQuad a x * fkmMat a i j) * w j)) := by ring
      linarith
    simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hd1 : (∑ i : Fin 16, ∑ j : Fin 16, (32 / 7 : ℝ) * (w i * (if i = j then (1 : ℝ) else 0) * w j)) =
        (32 / 7 : ℝ) * vecNormSq w := by
      simp_rw [← Finset.mul_sum]; congr 1
      unfold vecNormSq; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff : ∑ j ∈ Finset.univ.erase i, w i * (if i = j then (1 : ℝ) else 0) * w j = 0 :=
        Finset.sum_eq_zero (fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm])
      rw [hoff, add_zero]; simp; ring
    have hd2 : (∑ i : Fin 16, ∑ j : Fin 16, (64 / 7 : ℝ) * ((x i * w i) * (x j * w j))) =
        (64 / 7 : ℝ) * (∑ i : Fin 16, x i * w i) ^ 2 := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [← Finset.sum_mul, sq]
    have hd3 : (∑ i : Fin 16, ∑ j : Fin 16, 8 * (w i * (fkmRMat x i j * w j))) =
        8 * ∑ i : Fin 16, w i * fkmRVec x w i := by
      simp_rw [← Finset.mul_sum]; rfl
    have hd4 : (∑ i : Fin 16, ∑ j : Fin 16, 16 * ∑ a : Fin 5, (fkmVec a x i * w i) * (fkmVec a x j * w j)) =
        16 * ∑ a : Fin 5, (∑ i : Fin 16, fkmVec a x i * w i) ^ 2 := by
      simp_rw [← Finset.mul_sum]; congr 1
      have hs1 :
          (∑ i : Fin 16, ∑ j : Fin 16, ∑ a : Fin 5, (fkmVec a x i * w i) * (fkmVec a x j * w j)) =
            ∑ a : Fin 5, ∑ i : Fin 16, ∑ j : Fin 16, (fkmVec a x i * w i) * (fkmVec a x j * w j) := by
        calc (∑ i : Fin 16, ∑ j : Fin 16, ∑ a : Fin 5, (fkmVec a x i * w i) * (fkmVec a x j * w j))
            = ∑ i : Fin 16, ∑ a : Fin 5, ∑ j : Fin 16, (fkmVec a x i * w i) * (fkmVec a x j * w j) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ a : Fin 5, ∑ i : Fin 16, ∑ j : Fin 16, (fkmVec a x i * w i) * (fkmVec a x j * w j) :=
                Finset.sum_comm
      rw [hs1]; refine Finset.sum_congr rfl (fun a _ => ?_)
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, sq]
    rw [hd1, hd2, hd3, hd4]; ring
  have hxx_dot : (∑ i : Fin 16, x i * x i) = 1 := by simpa [vecNormSq, sq] using hx1
  have hxRx : (∑ i : Fin 16, x i * fkmRVec x x i) = (4 / 7 : ℝ) := by
    have hp : ∀ i : Fin 16, x i * fkmRVec x x i = ∑ a : Fin 5, fkmQuad a x * (x i * fkmVec a x i) := by
      intro i; rw [fkmRVec_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [hp]; rw [Finset.sum_comm]
    have ha : (∑ a : Fin 5, ∑ i : Fin 16, fkmQuad a x * (x i * fkmVec a x i)) =
        ∑ a : Fin 5, (fkmQuad a x) ^ 2 := by
      refine Finset.sum_congr rfl (fun a _ => ?_); rw [← Finset.mul_sum]; unfold fkmQuad; ring
    rw [ha, hq]
  have hxM : (∑ a : Fin 5, (∑ i : Fin 16, fkmVec a x i * x i) ^ 2) = (4 / 7 : ℝ) := by
    have ha : ∀ a : Fin 5, (∑ i : Fin 16, fkmVec a x i * x i) = fkmQuad a x := fun _ =>
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    simp_rw [ha, hq]
  have hxx : (∑ i : Fin 16, ∑ j : Fin 16, x i * fkmDefiningFunction.hess x i j * x j) = 0 := by
    rw [hquad_hess x, hx1, hxx_dot, hxRx, hxM]; ring
  let g := sphereGradientVec fkmDefiningFunction x
  let G := Real.sqrt (vecNormSq g)
  have hG_pos : 0 < G := Real.sqrt_pos.mpr (by rw [hG2]; norm_num)
  have hG_ne : G ≠ 0 := ne_of_gt hG_pos
  have hG_sq : G ^ 2 = (768 / 49 : ℝ) := by dsimp [G]; rw [Real.sq_sqrt (by rw [hG2]; norm_num), hG2]
  have hg_formula : ∀ i : Fin 16, g i = (32 / 7 : ℝ) * x i - 8 * fkmRVec x x i := by
    intro i; dsimp [g]; rw [fkm_sphereGradientVec_eq hx1 hx0 i, fkmDefiningFunction_grad, hx1, fkmRVec_eq_sum]; ring
  have hxg : (∑ i : Fin 16, x i * g i) = 0 := by
    have h1 : (∑ i : Fin 16, x i * g i) = ∑ i : Fin 16, fkmDefiningFunction.grad x i * x i := by
      refine Finset.sum_congr rfl (fun i _ => ?_); dsimp [g]; rw [fkm_sphereGradientVec_eq hx1 hx0 i]; ring
    rw [h1, hgx]
  have hgM : ∀ a : Fin 5, (∑ i : Fin 16, fkmVec a x i * g i) = -(24 / 7 : ℝ) * fkmQuad a x := by
    intro a
    have hp : ∀ i : Fin 16,
        fkmVec a x i * g i =
          (32 / 7 : ℝ) * (x i * fkmVec a x i) -
            8 * ∑ b : Fin 5, fkmQuad b x * (fkmVec a x i * fkmVec b x i) := by
      intro i; rw [hg_formula i, fkmRVec_eq_sum]
      have hs : fkmVec a x i * (∑ b : Fin 5, fkmQuad b x * fkmVec b x i) =
          ∑ b : Fin 5, fkmQuad b x * (fkmVec a x i * fkmVec b x i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hb : (∑ b : Fin 5, ∑ i : Fin 16, fkmQuad b x * (fkmVec a x i * fkmVec b x i)) = fkmQuad a x := by
      have hb1 : ∀ b : Fin 5,
          (∑ i : Fin 16, fkmQuad b x * (fkmVec a x i * fkmVec b x i)) =
            fkmQuad b x * (if a = b then 1 else 0) := fun b => by
        rw [← Finset.mul_sum, fkmVec_inner a b x, hx1]
      simp_rw [hb1]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ b ∈ Finset.univ.erase a, fkmQuad b x * (if a = b then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun b hb2 => by simp [(Finset.ne_of_mem_erase hb2).symm])
      rw [hoff, add_zero]; simp
    rw [hb]; unfold fkmQuad; ring
  have hgRg : (∑ i : Fin 16, g i * fkmRVec x g i) = -(3072 / 343 : ℝ) := by
    have hRg : ∀ i : Fin 16, fkmRVec x g i = (32 / 7 : ℝ) * fkmRVec x x i - (32 / 7 : ℝ) * x i := by
      intro i; unfold fkmRVec
      have hp : ∀ j : Fin 16,
          fkmRMat x i j * g j = (32 / 7 : ℝ) * (fkmRMat x i j * x j) - 8 * (fkmRMat x i j * fkmRVec x x j) := by
        intro j; rw [hg_formula j]; ring
      simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsqR : (∑ j : Fin 16, fkmRMat x i j * fkmRVec x x j) = (4 / 7 : ℝ) * x i := by
        unfold fkmRVec
        have h1 : (∑ j : Fin 16, fkmRMat x i j * ∑ k : Fin 16, fkmRMat x j k * x k) =
            ∑ k : Fin 16, (∑ j : Fin 16, fkmRMat x i j * fkmRMat x j k) * x k := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring))
        rw [h1]; simp_rw [fkmRMat_sq, hq]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff : ∑ k ∈ Finset.univ.erase i, ((4 / 7 : ℝ) * (if i = k then 1 else 0)) * x k = 0 :=
          Finset.sum_eq_zero (fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm])
        rw [hoff, add_zero]; simp
      rw [hsqR]; ring
    have hp2 : ∀ i : Fin 16,
        g i * fkmRVec x g i =
          (1024 / 49 : ℝ) * (x i * fkmRVec x x i) - (1024 / 49 : ℝ) * (x i) ^ 2 -
            (256 / 7 : ℝ) * (fkmRVec x x i) ^ 2 + (256 / 7 : ℝ) * (x i * fkmRVec x x i) := by
      intro i; rw [hRg i, hg_formula i]; ring
    simp_rw [hp2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (1024 / 49 : ℝ) * (∑ i : Fin 16, x i * fkmRVec x x i) - (1024 / 49 : ℝ) * vecNormSq x -
      (256 / 7 : ℝ) * vecNormSq (fkmRVec x x) + (256 / 7 : ℝ) * (∑ i : Fin 16, x i * fkmRVec x x i) = _
    rw [hxRx, hx1, fkmRVec_normSq, hx1, hq]; ring
  have hgg : (∑ i : Fin 16, ∑ j : Fin 16, g i * fkmDefiningFunction.hess x i j * g j) =
      (16 / 7 : ℝ) * (768 / 49 : ℝ) := by
    rw [hquad_hess g, hG2, hxg]
    have hgM_sum : (∑ a : Fin 5, (∑ i : Fin 16, fkmVec a x i * g i) ^ 2) = (576 / 49 : ℝ) * (4 / 7 : ℝ) := by
      simp_rw [hgM]
      have hp : ∀ a : Fin 5, (-(24 / 7 : ℝ) * fkmQuad a x) ^ 2 = (576 / 49 : ℝ) * (fkmQuad a x) ^ 2 :=
        fun _ => by ring
      simp_rw [hp, ← Finset.mul_sum, hq]
    rw [hgRg, hgM_sum]; ring
  have hnunu :
      (∑ i : Fin 16, ∑ j : Fin 16,
        sphereUnitNormalVec fkmDefiningFunction x i * fkmDefiningFunction.hess x i j *
          sphereUnitNormalVec fkmDefiningFunction x j) = (16 / 7 : ℝ) := by
    have hscale :
        (∑ i : Fin 16, ∑ j : Fin 16,
          sphereUnitNormalVec fkmDefiningFunction x i * fkmDefiningFunction.hess x i j *
            sphereUnitNormalVec fkmDefiningFunction x j) =
        (1 / G ^ 2) * (∑ i : Fin 16, ∑ j : Fin 16, g i * fkmDefiningFunction.hess x i j * g j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      unfold sphereUnitNormalVec; dsimp [g, G]; field_simp [hG_ne]
    rw [hscale, hgg, hG_sq]; ring
  unfold scaledMeanCurvatureExpr
  rw [htr, hxx, hnunu, hgx]; ring

/-! ### Trigonometric-Free Path-Connectedness of `M¹⁴ ⊂ S¹⁵` via `Spin(5)` and `Sp(2)` Chords -/

noncomputable def rPlus14 : ℝ := Real.sqrt ((1 + 2 / Real.sqrt 7) / 2)
noncomputable def rMinus14 : ℝ := Real.sqrt ((1 - 2 / Real.sqrt 7) / 2)

lemma rPlus14_rMinus14_props :
    0 < rPlus14 ∧ 0 < rMinus14 ∧
    rPlus14 ^ 2 = (1 + 2 / Real.sqrt 7) / 2 ∧
    rMinus14 ^ 2 = (1 - 2 / Real.sqrt 7) / 2 ∧
    rPlus14 ^ 2 + rMinus14 ^ 2 = 1 ∧
    rPlus14 ^ 2 - rMinus14 ^ 2 = 2 / Real.sqrt 7 := by
  have hs7_gt2 : (2 : ℝ) < Real.sqrt 7 := by
    have h1 : (2 : ℝ) ^ 2 < (Real.sqrt 7) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 7]
  have hs7_pos : (0 : ℝ) < Real.sqrt 7 := by linarith
  have hlt1 : 2 / Real.sqrt 7 < 1 := by rw [div_lt_one hs7_pos]; exact hs7_gt2
  have hp_pos : 0 < (1 + 2 / Real.sqrt 7) / 2 := by positivity
  have hm_pos : 0 < (1 - 2 / Real.sqrt 7) / 2 := by linarith
  have hp_sq : rPlus14 ^ 2 = (1 + 2 / Real.sqrt 7) / 2 := Real.sq_sqrt (le_of_lt hp_pos)
  have hm_sq : rMinus14 ^ 2 = (1 - 2 / Real.sqrt 7) / 2 := Real.sq_sqrt (le_of_lt hm_pos)
  exact ⟨Real.sqrt_pos.mpr hp_pos, Real.sqrt_pos.mpr hm_pos, hp_sq, hm_sq,
    by rw [hp_sq, hm_sq]; ring, by rw [hp_sq, hm_sq]; ring⟩

/-- Canonical basepoint `x₀ ∈ M¹⁴` (`x₀ 0 = r_+`, `x₀ 12 = r_-`, all other coordinates `0`). -/
noncomputable def fkmBasepoint14 (i : Fin 16) : ℝ :=
  if i = mk16 false false 0 then rPlus14
  else if i = mk16 true true 0 then rMinus14
  else 0

lemma fkmBasepoint14_mem_and_quads :
    vecNormSq fkmBasepoint14 = 1 ∧
    fkmDefiningFunction.val fkmBasepoint14 = 0 ∧
    fkmQuad 0 fkmBasepoint14 = 2 / Real.sqrt 7 ∧
    ∀ a : Fin 5, a ≠ 0 → fkmQuad a fkmBasepoint14 = 0 := by
  obtain ⟨_, _, _, _, hsum, hdiff⟩ := rPlus14_rMinus14_props
  let i0 : Fin 16 := mk16 false false 0
  let i12 : Fin 16 := mk16 true true 0
  have hi012 : i0 ≠ i12 := by decide
  have hval0 : fkmBasepoint14 i0 = rPlus14 := by unfold fkmBasepoint14; simp [i0]
  have hval12 : fkmBasepoint14 i12 = rMinus14 := by
    unfold fkmBasepoint14; simp [i0, i12, hi012.symm]
  have hother : ∀ i : Fin 16, i ≠ i0 → i ≠ i12 → fkmBasepoint14 i = 0 := by
    intro i h1 h2; unfold fkmBasepoint14; simp [i0, i12, h1, h2]
  have hpair_sum : ∀ F : Fin 16 → ℝ,
      (∀ i : Fin 16, i ≠ i0 → i ≠ i12 → F i = 0) →
      (∑ i : Fin 16, F i) = F i0 + F i12 := by
    intro F hF
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hmem12 : i12 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi012.symm, Finset.mem_univ i12⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hmem12]
    have hoff : ∑ i ∈ (Finset.univ.erase i0).erase i12, F i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      exact hF i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
    rw [hoff, add_zero]
  have hnorm : vecNormSq fkmBasepoint14 = 1 := by
    unfold vecNormSq
    rw [hpair_sum _ (fun i h1 h2 => by rw [hother i h1 h2]; ring), hval0, hval12, hsum]
  have hquad_eval : ∀ a : Fin 5,
      fkmQuad a fkmBasepoint14 =
        fkmMat a i0 i0 * rPlus14 ^ 2 + 2 * fkmMat a i0 i12 * (rPlus14 * rMinus14) +
          fkmMat a i12 i12 * rMinus14 ^ 2 := by
    intro a; unfold fkmQuad fkmVec
    rw [hpair_sum _ (fun i h1 h2 => by rw [hother i h1 h2, zero_mul])]
    rw [hpair_sum (fun j => fkmMat a i0 j * fkmBasepoint14 j) (fun j h1 h2 => by rw [hother j h1 h2, mul_zero])]
    rw [hpair_sum (fun j => fkmMat a i12 j * fkmBasepoint14 j) (fun j h1 h2 => by rw [hother j h1 h2, mul_zero])]
    rw [hval0, hval12, fkmMat_symm a i12 i0]; ring
  have hcross0 : ∀ a : Fin 5, fkmMat a i0 i12 = 0 := by
    intro a; unfold fkmMat fkmIntMat
    have hne : blk16 i0 ≠ blk16 i12 := by decide
    simp [hne]
  have hq0 : fkmQuad 0 fkmBasepoint14 = 2 / Real.sqrt 7 := by
    rw [hquad_eval 0, hcross0 0]
    have hm00 : fkmMat 0 i0 i0 = 1 := by unfold fkmMat; exact_mod_cast (by decide : fkmIntMat 0 i0 i0 = 1)
    have hm12 : fkmMat 0 i12 i12 = -1 := by unfold fkmMat; exact_mod_cast (by decide : fkmIntMat 0 i12 i12 = -1)
    rw [hm00, hm12]; linarith [hdiff]
  have hqa : ∀ a : Fin 5, a ≠ 0 → fkmQuad a fkmBasepoint14 = 0 := by
    intro a ha; rw [hquad_eval a, hcross0 a]
    have hd0 : ∀ a' : Fin 5, a' ≠ 0 → fkmIntMat a' i0 i0 = 0 ∧ fkmIntMat a' i12 i12 = 0 := by decide
    have h1 : fkmMat a i0 i0 = 0 := by unfold fkmMat; exact_mod_cast (hd0 a ha).1
    have h2 : fkmMat a i12 i12 = 0 := by unfold fkmMat; exact_mod_cast (hd0 a ha).2
    rw [h1, h2]; ring
  have hphi0 : fkmDefiningFunction.val fkmBasepoint14 = 0 := by
    rw [fkmDefiningFunction_val, hnorm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 5))]
    have hoff : ∑ a ∈ Finset.univ.erase (0 : Fin 5), (fkmQuad a fkmBasepoint14) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun a ha => by rw [hqa a (Finset.ne_of_mem_erase ha)]; ring)
    rw [hoff, add_zero, hq0, div_pow, Real.sq_sqrt (by norm_num)]; ring
  exact ⟨hnorm, hphi0, hq0, hqa⟩

private lemma same_open_of_arc {Sset U V : Set (Fin 16 → ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Sset ⊆ U ∪ V)
    (hDisj : ¬ (Sset ∩ (U ∩ V)).Nonempty)
    {x y : Fin 16 → ℝ} (γ : ℝ → Fin 16 → ℝ)
    (hCont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hMem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Sset) :
    x ∈ U → y ∈ U := by
  intro hxU
  by_contra hy_notU
  have hyS : y ∈ Sset := h1 ▸ hMem 1 ⟨zero_le_one, le_refl 1⟩
  have hyV : y ∈ V := (hUV hyS).resolve_left hy_notU
  have hpre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) := isPreconnected_Icc.image γ hCont
  have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
    rintro _ ⟨t, ht, rfl⟩; exact hUV (hMem t ht)
  have hitU : (γ '' Set.Icc (0 : ℝ) 1 ∩ U).Nonempty :=
    ⟨x, ⟨0, ⟨le_refl 0, zero_le_one⟩, h0⟩, hxU⟩
  have hitV : (γ '' Set.Icc (0 : ℝ) 1 ∩ V).Nonempty :=
    ⟨y, ⟨1, ⟨zero_le_one, le_refl 1⟩, h1⟩, hyV⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, htUV⟩ := hpre U V hU hV hsub hitU hitV
  exact hDisj ⟨γ t, hMem t ht, htUV⟩

private noncomputable def unitChordArc {k : ℕ} (u v : Fin k → ℝ) (t : ℝ) (i : Fin k) : ℝ :=
  let w : Fin k → ℝ := fun j => (1 - t) * u j + t * v j
  (1 / Real.sqrt (vecNormSq w)) * w i

private lemma unitChordArc_props {k : ℕ} {u v : Fin k → ℝ}
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1)
    (hne : u ≠ fun j => -v j) :
    ContinuousOn (unitChordArc u v) (Set.Icc (0 : ℝ) 1) ∧
    unitChordArc u v 0 = u ∧
    unitChordArc u v 1 = v ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, vecNormSq (unitChordArc u v t) = 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < vecNormSq (fun j => u j + unitChordArc u v t j)) := by
  let w : ℝ → Fin k → ℝ := fun t j => (1 - t) * u j + t * v j
  have hw_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < vecNormSq (w t) := by
    intro t ht
    by_contra hle
    have hz : vecNormSq (w t) = 0 := le_antisymm (not_lt.mp hle) (vecNormSq_nonneg _)
    have hcoord : ∀ j : Fin k, w t j = 0 := by
      intro j
      have hsq : (w t j) ^ 2 ≤ vecNormSq (w t) :=
        Finset.single_le_sum (fun l _ => sq_nonneg (w t l)) (Finset.mem_univ j)
      rw [hz] at hsq; nlinarith [sq_nonneg (w t j)]
    by_cases ht0 : t = 0
    · have hu0 : ∀ j : Fin k, u j = 0 := fun j => by
        have h := hcoord j; dsimp [w] at h; rw [ht0] at h; linarith
      have : vecNormSq u = 0 := Finset.sum_eq_zero (fun j _ => by rw [hu0 j]; ring)
      linarith [hu]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      by_cases ht1 : t = 1
      · have hv0 : ∀ j : Fin k, v j = 0 := fun j => by
          have h := hcoord j; dsimp [w] at h; rw [ht1] at h; linarith
        have : vecNormSq v = 0 := Finset.sum_eq_zero (fun j _ => by rw [hv0 j]; ring)
        linarith [hv]
      · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
        have hrel : ∀ j : Fin k, v j = -((1 - t) / t) * u j := fun j => by
          have h := hcoord j; dsimp [w] at h; field_simp [ne_of_gt ht_pos]; linarith
        have hv_norm : vecNormSq v = ((1 - t) / t) ^ 2 * vecNormSq u := by
          unfold vecNormSq; simp_rw [hrel]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hu, hv, mul_one] at hv_norm
        have hratio_pos : 0 < (1 - t) / t := div_pos (by linarith) ht_pos
        have hratio_one : (1 - t) / t = 1 := by nlinarith [hv_norm]
        apply hne; funext j; rw [hrel j, hratio_one]; ring
  have hw_cont : Continuous w :=
    continuous_pi (fun j =>
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
  have hwnorm_cont : Continuous (fun t : ℝ => vecNormSq (w t)) :=
    continuous_finsetSum Finset.univ (fun j _ => ((continuous_apply j).comp hw_cont).pow 2)
  have hcont : ContinuousOn (unitChordArc u v) (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.mpr (fun j => ?_)
    have hden : ContinuousOn (fun t : ℝ => Real.sqrt (vecNormSq (w t))) (Set.Icc 0 1) :=
      (Real.continuous_sqrt.comp hwnorm_cont).continuousOn
    exact (continuousOn_const.div hden
      (fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hw_pos t ht)))).mul
        ((continuous_apply j).comp hw_cont).continuousOn
  have h0 : unitChordArc u v 0 = u := by
    funext j; unfold unitChordArc
    have hw0 : (fun l => (1 - (0 : ℝ)) * u l + (0 : ℝ) * v l) = u := by funext l; ring
    change (1 / Real.sqrt (vecNormSq (fun l => (1 - (0 : ℝ)) * u l + (0 : ℝ) * v l))) *
      ((1 - (0 : ℝ)) * u j + (0 : ℝ) * v j) = u j
    rw [hw0, hu, Real.sqrt_one]; ring
  have h1 : unitChordArc u v 1 = v := by
    funext j; unfold unitChordArc
    have hw1 : (fun l => (1 - (1 : ℝ)) * u l + (1 : ℝ) * v l) = v := by funext l; ring
    change (1 / Real.sqrt (vecNormSq (fun l => (1 - (1 : ℝ)) * u l + (1 : ℝ) * v l))) *
      ((1 - (1 : ℝ)) * u j + (1 : ℝ) * v j) = v j
    rw [hw1, hv, Real.sqrt_one]; ring
  have hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, vecNormSq (unitChordArc u v t) = 1 := by
    intro t ht
    have hpos := hw_pos t ht
    unfold vecNormSq unitChordArc
    have hp : ∀ j : Fin k, ((1 / Real.sqrt (vecNormSq (w t))) * w t j) ^ 2 =
        (1 / Real.sqrt (vecNormSq (w t))) ^ 2 * (w t j) ^ 2 := fun _ => by ring
    change (∑ j : Fin k, ((1 / Real.sqrt (vecNormSq (w t))) * w t j) ^ 2) = 1
    simp_rw [hp, ← Finset.mul_sum]
    change (1 / Real.sqrt (vecNormSq (w t))) ^ 2 * vecNormSq (w t) = 1
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos), one_div_mul_cancel (ne_of_gt hpos)]
  refine ⟨hcont, h0, h1, hunit, ?_⟩
  intro t ht
  by_contra hle
  have hz : vecNormSq (fun j => u j + unitChordArc u v t j) = 0 :=
    le_antisymm (not_lt.mp hle) (vecNormSq_nonneg _)
  have hsum0 : ∀ j : Fin k, u j + unitChordArc u v t j = 0 := by
    intro j
    have hsq : (u j + unitChordArc u v t j) ^ 2 ≤ vecNormSq (fun l => u l + unitChordArc u v t l) := by
      unfold vecNormSq
      exact Finset.single_le_sum (f := fun l => (u l + unitChordArc u v t l) ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hz] at hsq; nlinarith [sq_nonneg (u j + unitChordArc u v t j)]
  let r : ℝ := Real.sqrt (vecNormSq (w t))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (hw_pos t ht)
  have hrel : ∀ j : Fin k, t * v j = -(1 - t + r) * u j := by
    intro j
    have h := hsum0 j; unfold unitChordArc at h
    change u j + (1 / r) * ((1 - t) * u j + t * v j) = 0 at h
    have hmul : r * (u j + (1 / r) * ((1 - t) * u j + t * v j)) = r * 0 := congrArg (fun z => r * z) h
    have hrc : r * ((1 / r) * ((1 - t) * u j + t * v j)) = (1 - t) * u j + t * v j := by
      field_simp [ne_of_gt hr_pos]
    linarith
  have hcoef_pos : 0 < 1 - t + r := by linarith [ht.2, hr_pos]
  have htv_norm : t ^ 2 * vecNormSq v = (1 - t + r) ^ 2 * vecNormSq u := by
    have h1 : t ^ 2 * vecNormSq v = ∑ j : Fin k, (t * v j) ^ 2 := by
      unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1]; simp_rw [hrel]
    unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hu, hv, mul_one, mul_one] at htv_norm
  have ht_eq : t = 1 - t + r := by nlinarith [ht.1, hcoef_pos, htv_norm]
  have ht_pos : 0 < t := by linarith
  apply hne; funext j
  have hj := hrel j; rw [← ht_eq] at hj
  have : t * (v j + u j) = 0 := by linarith
  have hvu := (mul_eq_zero.mp this).resolve_left (ne_of_gt ht_pos)
  linarith

def spinReflect (v : Fin 5 → ℝ) (x : Fin 16 → ℝ) (i : Fin 16) : ℝ :=
  ∑ a : Fin 5, v a * fkmVec a x i

private lemma spinReflect_props {v : Fin 5 → ℝ} (hv : vecNormSq v = 1) (x : Fin 16 → ℝ) :
    vecNormSq (spinReflect v x) = vecNormSq x ∧
    spinReflect v (spinReflect v x) = x ∧
    (∀ b : Fin 5,
      fkmQuad b (spinReflect v x) = 2 * v b * (∑ a : Fin 5, v a * fkmQuad a x) - fkmQuad b x) ∧
    fkmDefiningFunction.val (spinReflect v x) = fkmDefiningFunction.val x := by
  let Mv : Fin 16 → Fin 16 → ℝ := fun i j => ∑ a : Fin 5, v a * fkmMat a i j
  have hMv_eq : ∀ y i, spinReflect v y i = ∑ j : Fin 16, Mv i j * y j := by
    intro y i; unfold spinReflect fkmVec; dsimp [Mv]
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hMv_sym : ∀ i j, Mv i j = Mv j i := fun i j =>
    Finset.sum_congr rfl (fun a _ => by rw [fkmMat_symm a i j])
  have hMv_sq : ∀ i k : Fin 16, (∑ j : Fin 16, Mv i j * Mv j k) = if i = k then 1 else 0 := by
    intro i k
    have hexp : (∑ j : Fin 16, Mv i j * Mv j k) =
        ∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (∑ j : Fin 16, fkmMat a i j * fkmMat b j k) := by
      dsimp [Mv]
      have hj : ∀ j : Fin 16,
          (∑ a : Fin 5, v a * fkmMat a i j) * (∑ b : Fin 5, v b * fkmMat b j k) =
            ∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (fkmMat a i j * fkmMat b j k) := by
        intro j; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      simp_rw [hj]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum])
    have hsw : (∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (∑ j : Fin 16, fkmMat a i j * fkmMat b j k)) =
        ∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (∑ j : Fin 16, fkmMat b i j * fkmMat a j k) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    have h2 : 2 * (∑ j : Fin 16, Mv i j * Mv j k) =
        ∑ a : Fin 5, ∑ b : Fin 5, v a * v b *
          (∑ j : Fin 16, (fkmMat a i j * fkmMat b j k + fkmMat b i j * fkmMat a j k)) := by
      have hs2 : 2 * (∑ j : Fin 16, Mv i j * Mv j k) =
          (∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (∑ j : Fin 16, fkmMat a i j * fkmMat b j k)) +
          (∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (∑ j : Fin 16, fkmMat b i j * fkmMat a j k)) := by
        linarith [hexp, hsw]
      rw [hs2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.sum_add_distrib]; ring
    simp_rw [fkmMat_clifford] at h2
    have hrhs :
        (∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (if a = b then (if i = k then (2 : ℝ) else 0) else 0)) =
          2 * (vecNormSq v * (if i = k then 1 else 0)) := by
      unfold vecNormSq; rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ b ∈ Finset.univ.erase a,
          v a * v b * (if a = b then (if i = k then (2 : ℝ) else 0) else 0) = 0 :=
        Finset.sum_eq_zero (fun b hb => by simp [(Finset.ne_of_mem_erase hb).symm])
      rw [hoff, add_zero]; simp; split_ifs <;> ring
    rw [hrhs, hv, one_mul] at h2; linarith
  have hMv_dot : ∀ y z : Fin 16 → ℝ,
      (∑ i : Fin 16, spinReflect v y i * spinReflect v z i) = ∑ i : Fin 16, y i * z i := by
    intro y z; simp_rw [hMv_eq]
    have hexp : ∀ i : Fin 16,
        (∑ j : Fin 16, Mv i j * y j) * (∑ k : Fin 16, Mv i k * z k) =
          ∑ j : Fin 16, ∑ k : Fin 16, (Mv i j * y j) * (Mv i k * z k) := fun i => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    have hk : (∑ k : Fin 16, ∑ i : Fin 16, (Mv i j * y j) * (Mv i k * z k)) =
        ∑ k : Fin 16, y j * (∑ i : Fin 16, Mv j i * Mv i k) * z k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hMv_sym i j]; ring
    rw [hk]; simp_rw [hMv_sq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hoff : ∑ k ∈ Finset.univ.erase j, y j * (if j = k then (1 : ℝ) else 0) * z k = 0 :=
      Finset.sum_eq_zero (fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm])
    rw [hoff, add_zero]; simp
  have hnorm : vecNormSq (spinReflect v x) = vecNormSq x := by
    unfold vecNormSq; simpa [sq] using hMv_dot x x
  have hinv : spinReflect v (spinReflect v x) = x := by
    funext i; rw [hMv_eq (spinReflect v x) i]; simp_rw [hMv_eq x, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : (∑ k : Fin 16, ∑ j : Fin 16, Mv i j * (Mv j k * x k)) =
        ∑ k : Fin 16, (∑ j : Fin 16, Mv i j * Mv j k) * x k :=
      Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring))
    rw [h1]; simp_rw [hMv_sq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ k ∈ Finset.univ.erase i, (if i = k then (1 : ℝ) else 0) * x k = 0 :=
      Finset.sum_eq_zero (fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm])
    rw [hoff, add_zero]; simp
  have hPb_Mv : ∀ (b : Fin 5) (i : Fin 16),
      fkmVec b (spinReflect v x) i = 2 * v b * x i - spinReflect v (fkmVec b x) i := by
    intro b i
    have hsum : fkmVec b (spinReflect v x) i + spinReflect v (fkmVec b x) i = 2 * v b * x i := by
      unfold fkmVec; simp_rw [hMv_eq]
      have h1 : (∑ j : Fin 16, fkmMat b i j * ∑ k : Fin 16, Mv j k * x k) +
          (∑ j : Fin 16, Mv i j * ∑ k : Fin 16, fkmMat b j k * x k) =
          ∑ k : Fin 16, (∑ j : Fin 16, (fkmMat b i j * Mv j k + Mv i j * fkmMat b j k)) * x k := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have h2 : (∑ j : Fin 16, ∑ k : Fin 16, Mv i j * (fkmMat b j k * x k)) =
            ∑ k : Fin 16, ∑ j : Fin 16, Mv i j * (fkmMat b j k * x k) := Finset.sum_comm
        rw [h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]
      have hinner : ∀ k : Fin 16,
          (∑ j : Fin 16, (fkmMat b i j * Mv j k + Mv i j * fkmMat b j k)) =
            2 * v b * (if i = k then 1 else 0) := by
        intro k
        have hc : (∑ j : Fin 16, (fkmMat b i j * Mv j k + Mv i j * fkmMat b j k)) =
            ∑ a : Fin 5, v a * (∑ j : Fin 16, (fkmMat a i j * fkmMat b j k + fkmMat b i j * fkmMat a j k)) := by
          have hp : ∀ j : Fin 16, fkmMat b i j * Mv j k + Mv i j * fkmMat b j k =
              ∑ a : Fin 5, v a * (fkmMat a i j * fkmMat b j k + fkmMat b i j * fkmMat a j k) := by
            intro j; dsimp [Mv]; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          simp_rw [hp]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
        rw [hc]; simp_rw [fkmMat_clifford]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
        have hoff : ∑ a ∈ Finset.univ.erase b,
            v a * (if a = b then (if i = k then (2 : ℝ) else 0) else 0) = 0 :=
          Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
        rw [hoff, add_zero]; simp; split_ifs <;> ring
      simp_rw [hinner]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff : ∑ k ∈ Finset.univ.erase i, (2 * v b * (if i = k then (1 : ℝ) else 0)) * x k = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm])
      rw [hoff, add_zero]; simp
    linarith
  have hquad_tr : ∀ b : Fin 5,
      fkmQuad b (spinReflect v x) = 2 * v b * (∑ a : Fin 5, v a * fkmQuad a x) - fkmQuad b x := by
    intro b
    unfold fkmQuad
    simp_rw [hPb_Mv b, mul_sub, Finset.sum_sub_distrib, hMv_dot x (fkmVec b x)]
    have hfirst : (∑ i : Fin 16, spinReflect v x i * (2 * v b * x i)) =
        2 * v b * (∑ a : Fin 5, v a * (∑ i : Fin 16, x i * fkmVec a x i)) := by
      have hp : ∀ i : Fin 16, spinReflect v x i * (2 * v b * x i) =
          (2 * v b) * ∑ a : Fin 5, v a * (x i * fkmVec a x i) := by
        intro i; unfold spinReflect
        have hs : (∑ a : Fin 5, v a * fkmVec a x i) * (2 * v b * x i) =
            (2 * v b) * ∑ a : Fin 5, v a * (x i * fkmVec a x i) := by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        exact hs
      simp_rw [hp, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    rw [hfirst]
  have hphi : fkmDefiningFunction.val (spinReflect v x) = fkmDefiningFunction.val x := by
    rw [fkmDefiningFunction_val, fkmDefiningFunction_val, hnorm]
    congr 2
    let S := ∑ a : Fin 5, v a * fkmQuad a x
    have hp : ∀ b : Fin 5,
        (fkmQuad b (spinReflect v x)) ^ 2 =
          4 * S ^ 2 * (v b) ^ 2 - 4 * S * (v b * fkmQuad b x) + (fkmQuad b x) ^ 2 := by
      intro b; rw [hquad_tr b]; dsimp [S]; ring
    simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change 4 * S ^ 2 * vecNormSq v - 4 * S * S + ∑ b : Fin 5, (fkmQuad b x) ^ 2 = _
    rw [hv]; ring
  exact ⟨hnorm, hinv, hquad_tr, hphi⟩

/-- Single non-antipodal `Spin(5)` alignment arc moving `c = (√7/2) q(x) ∈ S⁴` to `target ∈ S⁴`. -/
private lemma spin_align_step {Sset U V : Set (Fin 16 → ℝ)}
    (hSset : Sset = {x : Fin 16 → ℝ | vecNormSq x = 1 ∧ fkmDefiningFunction.val x = 0})
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Sset ⊆ U ∪ V)
    (hDisj : ¬ (Sset ∩ (U ∩ V)).Nonempty)
    {x : Fin 16 → ℝ} (hxS : x ∈ Sset) (hxU : x ∈ U)
    {c target : Fin 5 → ℝ} (hc_unit : vecNormSq c = 1) (ht_unit : vecNormSq target = 1)
    (hc_quad : ∀ a : Fin 5, fkmQuad a x = (2 / Real.sqrt 7) * c a)
    (hne : c ≠ fun a => -target a) :
    ∃ y ∈ Sset, y ∈ U ∧ ∀ a : Fin 5, fkmQuad a y = (2 / Real.sqrt 7) * target a := by
  obtain ⟨harc_c, harc0, harc1, harc_unit, hsum_pos⟩ := unitChordArc_props hc_unit ht_unit hne
  let mid : ℝ → Fin 5 → ℝ := fun t a =>
    (1 / Real.sqrt (vecNormSq (fun b => c b + unitChordArc c target t b))) *
      (c a + unitChordArc c target t a)
  have hmid_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, vecNormSq (mid t) = 1 := by
    intro t ht
    have hpos := hsum_pos t ht
    unfold vecNormSq; dsimp [mid]
    have hp : ∀ a : Fin 5,
        ((1 / Real.sqrt (vecNormSq (fun b => c b + unitChordArc c target t b))) *
          (c a + unitChordArc c target t a)) ^ 2 =
        (1 / Real.sqrt (vecNormSq (fun b => c b + unitChordArc c target t b))) ^ 2 *
          (c a + unitChordArc c target t a) ^ 2 := fun _ => by ring
    simp_rw [hp, ← Finset.mul_sum]
    change (1 / Real.sqrt (vecNormSq (fun b => c b + unitChordArc c target t b))) ^ 2 *
      vecNormSq (fun b => c b + unitChordArc c target t b) = 1
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos), one_div_mul_cancel (ne_of_gt hpos)]
  let γ : ℝ → Fin 16 → ℝ := fun t => spinReflect (mid t) (spinReflect c x)
  have hmid_cont : ContinuousOn mid (Set.Icc (0 : ℝ) 1) := by
    have hsum_c : ContinuousOn (fun t b => c b + unitChordArc c target t b) (Set.Icc 0 1) :=
      continuousOn_pi.mpr (fun b => continuousOn_const.add ((continuous_apply b).comp_continuousOn harc_c))
    have hnorm_c : ContinuousOn (fun t => vecNormSq (fun b => c b + unitChordArc c target t b)) (Set.Icc 0 1) :=
      continuousOn_finsetSum Finset.univ (fun b _ => (((continuous_apply b).comp_continuousOn hsum_c).pow 2))
    refine continuousOn_pi.mpr (fun a => ?_)
    exact (continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hnorm_c)
      (fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hsum_pos t ht)))).mul
        ((continuous_apply a).comp_continuousOn hsum_c)
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.mpr (fun i => ?_)
    dsimp [γ]; unfold spinReflect
    exact continuousOn_finsetSum Finset.univ (fun a _ =>
      ((continuous_apply a).comp_continuousOn hmid_cont).mul continuousOn_const)
  have hγ0 : γ 0 = x := by
    have hmid0 : mid 0 = c := by
      funext a; dsimp [mid]; rw [harc0]
      have h4 : vecNormSq (fun b => c b + c b) = 4 := by
        unfold vecNormSq
        have hp : ∀ b : Fin 5, (c b + c b) ^ 2 = 4 * (c b) ^ 2 := fun _ => by ring
        simp_rw [hp, ← Finset.mul_sum]; change 4 * vecNormSq c = 4; rw [hc_unit]; ring
      rw [h4]
      have hs4 : Real.sqrt 4 = 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
      rw [hs4]; ring
    dsimp [γ]; rw [hmid0]; exact (spinReflect_props hc_unit x).2.1
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Sset := by
    intro t ht
    rw [hSset] at hxS ⊢
    have h1 := spinReflect_props hc_unit x
    have h2 := spinReflect_props (hmid_unit t ht) (spinReflect c x)
    exact ⟨by rw [h2.1, h1.1, hxS.1], by rw [h2.2.2.2, h1.2.2.2, hxS.2]⟩
  refine ⟨γ 1, hγ_mem 1 ⟨zero_le_one, le_refl 1⟩,
    same_open_of_arc hU hV hUV hDisj γ hγ_cont hγ0 rfl hγ_mem hxU, ?_⟩
  intro a
  have h1 := spinReflect_props hc_unit x
  have hq_c : ∀ b : Fin 5, fkmQuad b (spinReflect c x) = (2 / Real.sqrt 7) * c b := by
    intro b; rw [h1.2.2.1 b]
    have hsum_c : (∑ d : Fin 5, c d * fkmQuad d x) = 2 / Real.sqrt 7 := by
      simp_rw [hc_quad]
      have hp : ∀ d : Fin 5, c d * ((2 / Real.sqrt 7) * c d) = (2 / Real.sqrt 7) * (c d) ^ 2 :=
        fun _ => by ring
      simp_rw [hp, ← Finset.mul_sum]; change (2 / Real.sqrt 7) * vecNormSq c = _; rw [hc_unit]; ring
    rw [hsum_c, hc_quad b]; ring
  have h2 := (spinReflect_props (hmid_unit 1 ⟨zero_le_one, le_refl 1⟩) (spinReflect c x)).2.2.1 a
  dsimp [γ]; rw [h2]
  simp_rw [hq_c]
  have hpos1 := hsum_pos 1 ⟨zero_le_one, le_refl 1⟩
  rw [harc1] at hpos1
  have hmid1 : ∀ b : Fin 5, mid 1 b =
      (1 / Real.sqrt (vecNormSq (fun d => c d + target d))) * (c b + target b) := by
    intro b; dsimp [mid]; rw [harc1]
  simp_rw [hmid1]
  let N := vecNormSq (fun d => c d + target d)
  have hN_pos : 0 < N := hpos1
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hN_eq : N = 2 + 2 * ∑ d : Fin 5, c d * target d := by
    dsimp [N]; unfold vecNormSq
    have hp : ∀ d : Fin 5, (c d + target d) ^ 2 = (c d) ^ 2 + (target d) ^ 2 + 2 * (c d * target d) :=
      fun _ => by ring
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
    change vecNormSq c + vecNormSq target + 2 * ∑ d : Fin 5, c d * target d = _
    rw [hc_unit, ht_unit]; ring
  have hdot_ct : (∑ d : Fin 5, (c d + target d) * c d) = N / 2 := by
    rw [hN_eq]
    have hp : ∀ d : Fin 5, (c d + target d) * c d = (c d) ^ 2 + c d * target d := fun _ => by ring
    simp_rw [hp, Finset.sum_add_distrib]
    change vecNormSq c + ∑ d : Fin 5, c d * target d = _
    rw [hc_unit]; ring
  have hsum_mid :
      (∑ d : Fin 5, ((1 / Real.sqrt N) * (c d + target d)) * ((2 / Real.sqrt 7) * c d)) =
        (1 / Real.sqrt 7) * (N / Real.sqrt N) := by
    have hp : ∀ d : Fin 5,
        ((1 / Real.sqrt N) * (c d + target d)) * ((2 / Real.sqrt 7) * c d) =
          ((2 / (Real.sqrt 7 * Real.sqrt N)) * ((c d + target d) * c d)) := fun _ => by ring
    simp_rw [hp, ← Finset.mul_sum, hdot_ct]
    have hsN_ne : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos)
    have hs7_ne : Real.sqrt 7 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hsN_ne, hs7_ne]
  change 2 * ((1 / Real.sqrt N) * (c a + target a)) *
      (∑ d : Fin 5, ((1 / Real.sqrt N) * (c d + target d)) * ((2 / Real.sqrt 7) * c d)) -
      (2 / Real.sqrt 7) * c a = (2 / Real.sqrt 7) * target a
  rw [hsum_mid]
  have hsN_sq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt (le_of_lt hN_pos)
  have hsN_ne : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos)
  have hs7_ne : Real.sqrt 7 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hsN_ne, hs7_ne]
  rw [hsN_sq]
  field_simp [hN_ne]
  ring

/-- Quaternion multiplication on `ℝ⁴ = Fin 4 → ℝ` and conjugate `quatConj`. -/
def quatMul (p q : Fin 4 → ℝ) (s : Fin 4) : ℝ :=
  if s.1 = 0 then p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3
  else if s.1 = 1 then p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2
  else if s.1 = 2 then p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1
  else p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0

def quatConj (p : Fin 4 → ℝ) (s : Fin 4) : ℝ :=
  if s.1 = 0 then p 0 else -p s

private lemma quatMul_props (p q : Fin 4 → ℝ) :
    vecNormSq (quatMul p q) = vecNormSq p * vecNormSq q ∧
    quatMul p (stdBasisVec 0) = p ∧
    quatMul p (quatConj p) = (fun s => if s = 0 then vecNormSq p else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold vecNormSq quatMul
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp; ring
  · funext ⟨sv, hsv⟩
    have hcases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      { unfold quatMul stdBasisVec; dsimp; ring }
  · funext ⟨sv, hsv⟩
    have hcases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · unfold quatMul quatConj vecNormSq; rw [Fin.sum_univ_four]; dsimp; simp; ring
    · have hne : (⟨1, hsv⟩ : Fin 4) ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ↓reduceIte]; unfold quatMul quatConj; dsimp; ring
    · have hne : (⟨2, hsv⟩ : Fin 4) ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ↓reduceIte]; unfold quatMul quatConj; dsimp; ring
    · have hne : (⟨3, hsv⟩ : Fin 4) ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ↓reduceIte]; unfold quatMul quatConj; dsimp; ring

private lemma fkmBlockInt_quatMul_comm (a : Fin 5) (hi : Bool) (si : Fin 4)
    (g : Bool → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    (∑ hj : Bool, ∑ sj : Fin 4, (fkmBlockInt a hi si hj sj : ℝ) * quatMul (g hj) q sj) =
      quatMul (fun s' => ∑ hj : Bool, ∑ sj : Fin 4, (fkmBlockInt a hi s' hj sj : ℝ) * g hj sj) q si := by
  simp_rw [Fintype.sum_bool, Fin.sum_univ_four]
  rcases a with ⟨av, hav⟩
  rcases si with ⟨sv, hsv⟩
  have ha_cases : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 ∨ av = 4 := by omega
  have hs_cases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
  cases hi <;> rcases ha_cases with rfl | rfl | rfl | rfl | rfl <;>
    rcases hs_cases with rfl | rfl | rfl | rfl <;>
    { unfold quatMul fkmBlockInt quatImgInt; dsimp; norm_num; try ring }

/-- Right quaternion multiplication on block `b₀ : Bool` of `ℝ¹⁶`. -/
def rightQuatAct (b₀ : Bool) (q : Fin 4 → ℝ) (z : Fin 16 → ℝ) (i : Fin 16) : ℝ :=
  if blk16 i = b₀ then
    quatMul (fun s => z (mk16 (half16 i) b₀ s)) q (slot16 i)
  else z i

private lemma rightQuatAct_preserves {b₀ : Bool} {q : Fin 4 → ℝ} (hq : vecNormSq q = 1)
    (z : Fin 16 → ℝ) :
    vecNormSq (rightQuatAct b₀ q z) = vecNormSq z ∧
    (∀ a : Fin 5, fkmQuad a (rightQuatAct b₀ q z) = fkmQuad a z) ∧
    fkmDefiningFunction.val (rightQuatAct b₀ q z) = fkmDefiningFunction.val z := by
  have hnorm : vecNormSq (rightQuatAct b₀ q z) = vecNormSq z := by
    unfold vecNormSq
    rw [sum_fin16_eq_triple, sum_fin16_eq_triple]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun b _ => ?_))
    unfold rightQuatAct
    simp only [blk16_mk16, half16_mk16, slot16_mk16]
    by_cases hb : b = b₀
    · subst hb; simp only [↓reduceIte]
      change vecNormSq (quatMul (fun s => z (mk16 h b s)) q) = vecNormSq (fun s => z (mk16 h b s))
      rw [(quatMul_props _ q).1, hq, mul_one]
    · simp [hb]
  have hcomm_vec : ∀ (a : Fin 5) (i : Fin 16),
      fkmVec a (rightQuatAct b₀ q z) i = rightQuatAct b₀ q (fkmVec a z) i := by
    intro a i
    unfold rightQuatAct fkmVec
    by_cases hbi : blk16 i = b₀
    · simp only [hbi, ↓reduceIte]
      rw [sum_fin16_eq_triple, Finset.sum_comm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀)]
      have hoff : ∑ bl ∈ Finset.univ.erase b₀, ∑ h : Bool, ∑ s : Fin 4,
          fkmMat a i (mk16 h bl s) *
            (if blk16 (mk16 h bl s) = b₀ then quatMul (fun s' => z (mk16 (half16 (mk16 h bl s)) b₀ s')) q (slot16 (mk16 h bl s))
             else z (mk16 h bl s)) = 0 := by
        refine Finset.sum_eq_zero (fun bl hbl => Finset.sum_eq_zero (fun h _ => Finset.sum_eq_zero (fun s _ => ?_)))
        have hne : b₀ ≠ bl := (Finset.mem_erase.mp hbl).1.symm
        unfold fkmMat fkmIntMat; simp [blk16_mk16, hbi, hne]
      rw [hoff, add_zero]
      simp only [blk16_mk16, half16_mk16, slot16_mk16, ↓reduceIte]
      have hmat : ∀ h s, fkmMat a i (mk16 h b₀ s) = (fkmBlockInt a (half16 i) (slot16 i) h s : ℝ) := by
        intro h s; unfold fkmMat fkmIntMat; simp [blk16_mk16, half16_mk16, slot16_mk16, hbi]
      simp_rw [hmat, fkmBlockInt_quatMul_comm a (half16 i) (slot16 i) (fun h s => z (mk16 h b₀ s)) q]
      congr 1; funext s'
      conv_rhs => rw [sum_fin16_eq_triple, Finset.sum_comm]
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀)]
      have hoff2 : ∑ bl ∈ Finset.univ.erase b₀, ∑ h : Bool, ∑ s : Fin 4,
          fkmMat a (mk16 (half16 i) b₀ s') (mk16 h bl s) * z (mk16 h bl s) = 0 := by
        refine Finset.sum_eq_zero (fun bl hbl => Finset.sum_eq_zero (fun h _ => Finset.sum_eq_zero (fun s _ => ?_)))
        have hne : b₀ ≠ bl := (Finset.mem_erase.mp hbl).1.symm
        unfold fkmMat fkmIntMat; simp [blk16_mk16, hne]
      rw [hoff2, add_zero]
      refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun s _ => ?_))
      unfold fkmMat fkmIntMat; simp [blk16_mk16, half16_mk16, slot16_mk16]
    · simp only [hbi, ↓reduceIte]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hbj : blk16 j = b₀
      · have hne : blk16 i ≠ blk16 j := fun h => hbi (h.trans hbj)
        unfold fkmMat fkmIntMat; simp [hne]
      · simp [hbj]
  have hdot_pres : ∀ y w : Fin 16 → ℝ,
      (∑ i : Fin 16, rightQuatAct b₀ q y i * rightQuatAct b₀ q w i) = ∑ i : Fin 16, y i * w i := by
    intro y w
    have hpol : ∀ u v : Fin 16 → ℝ,
        (∑ i : Fin 16, u i * v i) = (vecNormSq (fun i => u i + v i) - vecNormSq u - vecNormSq v) / 2 := by
      intro u v; unfold vecNormSq
      have hp : ∀ i : Fin 16, (u i + v i) ^ 2 = (u i) ^ 2 + (v i) ^ 2 + 2 * (u i * v i) := fun _ => by ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hlin : (fun i => rightQuatAct b₀ q y i + rightQuatAct b₀ q w i) =
        rightQuatAct b₀ q (fun i => y i + w i) := by
      funext i; unfold rightQuatAct
      by_cases hb : blk16 i = b₀
      · simp only [hb, ↓reduceIte]
        rcases hs : slot16 i with ⟨sv, hsv⟩
        have hc : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl <;> { unfold quatMul; dsimp; ring }
      · simp [hb]
    -- Re-use hnorm for arbitrary input vector:
    have hnorm_any : ∀ u : Fin 16 → ℝ, vecNormSq (rightQuatAct b₀ q u) = vecNormSq u := by
      intro u; unfold vecNormSq; rw [sum_fin16_eq_triple, sum_fin16_eq_triple]
      refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun b _ => ?_))
      unfold rightQuatAct; simp only [blk16_mk16, half16_mk16, slot16_mk16]
      by_cases hb : b = b₀
      · subst hb; simp only [↓reduceIte]
        change vecNormSq (quatMul (fun s => u (mk16 h b s)) q) = vecNormSq (fun s => u (mk16 h b s))
        rw [(quatMul_props _ q).1, hq, mul_one]
      · simp [hb]
    rw [hpol (rightQuatAct b₀ q y) (rightQuatAct b₀ q w), hlin,
      hnorm_any (fun i => y i + w i), hnorm_any y, hnorm_any w, ← hpol y w]
  have hquad : ∀ a : Fin 5, fkmQuad a (rightQuatAct b₀ q z) = fkmQuad a z := by
    intro a; unfold fkmQuad; simp_rw [hcomm_vec a]; exact hdot_pres z (fkmVec a z)
  have hphi : fkmDefiningFunction.val (rightQuatAct b₀ q z) = fkmDefiningFunction.val z := by
    rw [fkmDefiningFunction_val, fkmDefiningFunction_val, hnorm]; simp_rw [hquad]
  exact ⟨hnorm, hquad, hphi⟩

private lemma rightQuat_align_block {Sset U V : Set (Fin 16 → ℝ)}
    (hSset : Sset = {x : Fin 16 → ℝ | vecNormSq x = 1 ∧ fkmDefiningFunction.val x = 0})
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Sset ⊆ U ∪ V)
    (hDisj : ¬ (Sset ∩ (U ∩ V)).Nonempty)
    (b₀ h₀ : Bool) {z : Fin 16 → ℝ} (hzS : z ∈ Sset) (hzU : z ∈ U) :
    ∃ z' ∈ Sset, z' ∈ U ∧
      (∀ a : Fin 5, fkmQuad a z' = fkmQuad a z) ∧
      (∀ i : Fin 16, blk16 i ≠ b₀ → z' i = z i) ∧
      (∀ s : Fin 4, z' (mk16 h₀ b₀ s) =
        if s = 0 then Real.sqrt (vecNormSq (fun s' => z (mk16 h₀ b₀ s'))) else 0) := by
  let p : Fin 4 → ℝ := fun s => z (mk16 h₀ b₀ s)
  by_cases hp0 : vecNormSq p = 0
  · refine ⟨z, hzS, hzU, fun _ => rfl, fun _ _ => rfl, fun s => ?_⟩
    have hps : p s = 0 := by
      have hsq : (p s) ^ 2 ≤ vecNormSq p :=
        Finset.single_le_sum (fun l _ => sq_nonneg (p l)) (Finset.mem_univ s)
      rw [hp0] at hsq; nlinarith [sq_nonneg (p s)]
    rw [hp0, Real.sqrt_zero, ite_self]; exact hps
  · have hp_pos : 0 < vecNormSq p := lt_of_le_of_ne (vecNormSq_nonneg p) (Ne.symm hp0)
    let rp := Real.sqrt (vecNormSq p)
    have hrp_pos : 0 < rp := Real.sqrt_pos.mpr hp_pos
    let q : Fin 4 → ℝ := fun s => (1 / rp) * quatConj p s
    have hq_unit : vecNormSq q = 1 := by
      unfold vecNormSq; dsimp [q]
      have hp_conj : vecNormSq (quatConj p) = vecNormSq p := by
        unfold vecNormSq quatConj; rw [Fin.sum_univ_four, Fin.sum_univ_four]; dsimp; ring
      have h1 : ∀ s : Fin 4, ((1 / rp) * quatConj p s) ^ 2 = (1 / rp) ^ 2 * (quatConj p s) ^ 2 :=
        fun _ => by ring
      simp_rw [h1, ← Finset.mul_sum]; change (1 / rp) ^ 2 * vecNormSq (quatConj p) = 1
      rw [hp_conj, div_pow, one_pow]; dsimp [rp]
      rw [Real.sq_sqrt (le_of_lt hp_pos), one_div_mul_cancel (ne_of_gt hp_pos)]
    -- Helper: transfer along `rightQuatAct b₀ (unitChordArc u v t)`
    have hstep : ∀ (u v : Fin 4 → ℝ) (w : Fin 16 → ℝ),
        vecNormSq u = 1 → vecNormSq v = 1 → (u ≠ fun s => -v s) →
        w ∈ Sset → rightQuatAct b₀ u w ∈ U →
        rightQuatAct b₀ v w ∈ Sset ∧ rightQuatAct b₀ v w ∈ U := by
      intro u v w hu hv huv hwS hwuU
      obtain ⟨hc, h0, h1, hunit, _⟩ := unitChordArc_props hu hv huv
      let γ : ℝ → Fin 16 → ℝ := fun t => rightQuatAct b₀ (unitChordArc u v t) w
      have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
        refine continuousOn_pi.mpr (fun i => ?_)
        dsimp [γ]; unfold rightQuatAct
        by_cases hb : blk16 i = b₀
        · simp only [hb, ↓reduceIte]
          rcases hs : slot16 i with ⟨sv, hsv⟩
          have hcases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
          have hci : ∀ s : Fin 4, ContinuousOn (fun t => unitChordArc u v t s) (Set.Icc 0 1) :=
            fun s => (continuous_apply s).comp_continuousOn hc
          rcases hcases with h0s | h1s | h2s | h3s
          · unfold quatMul; simp only [h0s, ↓reduceIte]
            exact (((continuousOn_const.mul (hci 0)).sub (continuousOn_const.mul (hci 1))).sub
              (continuousOn_const.mul (hci 2))).sub (continuousOn_const.mul (hci 3))
          · unfold quatMul; simp only [h1s, Nat.one_ne_zero, ↓reduceIte]
            exact (((continuousOn_const.mul (hci 1)).add (continuousOn_const.mul (hci 0))).add
              (continuousOn_const.mul (hci 3))).sub (continuousOn_const.mul (hci 2))
          · unfold quatMul; simp only [h2s, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
            exact (((continuousOn_const.mul (hci 2)).sub (continuousOn_const.mul (hci 3))).add
              (continuousOn_const.mul (hci 0))).add (continuousOn_const.mul (hci 1))
          · unfold quatMul; simp only [h3s, (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1), (by decide : (3 : ℕ) ≠ 2), ↓reduceIte]
            exact (((continuousOn_const.mul (hci 3)).add (continuousOn_const.mul (hci 2))).sub
              (continuousOn_const.mul (hci 1))).add (continuousOn_const.mul (hci 0))
        · simp [hb]; exact continuousOn_const
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Sset := by
        intro t ht; rw [hSset] at hwS ⊢
        have hpr := rightQuatAct_preserves (b₀ := b₀) (hunit t ht) w
        exact ⟨by rw [hpr.1, hwS.1], by rw [hpr.2.2, hwS.2]⟩
      have hγ0 : γ 0 = rightQuatAct b₀ u w := by dsimp [γ]; rw [h0]
      have hγ1 : γ 1 = rightQuatAct b₀ v w := by dsimp [γ]; rw [h1]
      exact ⟨hγ1 ▸ hγ_mem 1 ⟨zero_le_one, le_refl 1⟩,
        same_open_of_arc hU hV hUV hDisj γ hγ_cont hγ0 hγ1 hγ_mem hwuU⟩
    let e0 : Fin 4 → ℝ := stdBasisVec 0
    let e1 : Fin 4 → ℝ := stdBasisVec 1
    have he0_unit : vecNormSq e0 = 1 := by
      unfold vecNormSq e0 stdBasisVec; rw [Fin.sum_univ_four]; norm_num
    have he1_unit : vecNormSq e1 = 1 := by
      unfold vecNormSq e1 stdBasisVec; rw [Fin.sum_univ_four]; norm_num
    have hid_act : rightQuatAct b₀ e0 z = z := by
      funext i; unfold rightQuatAct
      by_cases hb : blk16 i = b₀
      · simp only [hb, ↓reduceIte]; dsimp [e0]
        rw [(quatMul_props (fun s => z (mk16 (half16 i) b₀ s)) (stdBasisVec 0)).2.1, ← hb]
        dsimp only
        exact congrArg z (mk16_eta i)
      · simp [hb]
    have hze0U : rightQuatAct b₀ e0 z ∈ U := by rwa [hid_act]
    have hzq : rightQuatAct b₀ q z ∈ Sset ∧ rightQuatAct b₀ q z ∈ U := by
      by_cases hanti : e0 = fun s => -q s
      · have he01 : e0 ≠ fun s => -e1 s := by
          intro h; have h0 := congrFun h 0; dsimp [e0, e1, stdBasisVec] at h0; norm_num at h0
        have he1q : e1 ≠ fun s => -q s := by
          intro h; have h0 := congrFun h 0; have ha0 := congrFun hanti 0
          dsimp [e0, e1, stdBasisVec] at h0 ha0; linarith
        have hs1 := hstep e0 e1 z he0_unit he1_unit he01 hzS hze0U
        exact hstep e1 q z he1_unit hq_unit he1q hzS hs1.2
      · exact hstep e0 q z he0_unit hq_unit hanti hzS hze0U
    have hpr := rightQuatAct_preserves (b₀ := b₀) hq_unit z
    refine ⟨rightQuatAct b₀ q z, hzq.1, hzq.2, hpr.2.1,
      fun i hi => by unfold rightQuatAct; simp [hi], fun s => ?_⟩
    unfold rightQuatAct
    simp only [blk16_mk16, half16_mk16, slot16_mk16, ↓reduceIte]
    change quatMul p q s = if s = 0 then rp else 0
    have hlin_q : quatMul p q s = (1 / rp) * quatMul p (quatConj p) s := by
      rcases s with ⟨sv, hsv⟩
      have hc : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> { unfold quatMul; dsimp [q]; ring }
    rw [hlin_q, (quatMul_props p q).2.2]
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte]
      have hsq : vecNormSq p = rp ^ 2 := (Real.sq_sqrt (le_of_lt hp_pos)).symm
      rw [hsq]; field_simp [ne_of_gt hrp_pos]
    · simp [hs0]

/-- `2 × 2` orthogonal block rotation between `b = false` and `b = true` on `ℝ¹⁶`. -/
def blockRotAct (α β : ℝ) (z : Fin 16 → ℝ) (i : Fin 16) : ℝ :=
  if blk16 i = false then
    α * z (mk16 (half16 i) false (slot16 i)) + β * z (mk16 (half16 i) true (slot16 i))
  else
    -β * z (mk16 (half16 i) false (slot16 i)) + α * z (mk16 (half16 i) true (slot16 i))

private lemma blockRotAct_preserves {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 = 1) (z : Fin 16 → ℝ) :
    vecNormSq (blockRotAct α β z) = vecNormSq z ∧
    (∀ a : Fin 5, fkmQuad a (blockRotAct α β z) = fkmQuad a z) ∧
    fkmDefiningFunction.val (blockRotAct α β z) = fkmDefiningFunction.val z := by
  have hnorm_any : ∀ u : Fin 16 → ℝ, vecNormSq (blockRotAct α β u) = vecNormSq u := by
    intro u; unfold vecNormSq
    rw [sum_fin16_eq_triple, sum_fin16_eq_triple]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    unfold blockRotAct; simp only [blk16_mk16, half16_mk16, slot16_mk16, Bool.true_eq_false, ↓reduceIte]
    calc
      (-β * u (mk16 h false s) + α * u (mk16 h true s)) ^ 2 +
          (α * u (mk16 h false s) + β * u (mk16 h true s)) ^ 2
        = (α ^ 2 + β ^ 2) * ((u (mk16 h true s)) ^ 2 + (u (mk16 h false s)) ^ 2) := by ring
      _ = (u (mk16 h true s)) ^ 2 + (u (mk16 h false s)) ^ 2 := by rw [hαβ, one_mul]
  have hcomm : ∀ (a : Fin 5) (i : Fin 16),
      fkmVec a (blockRotAct α β z) i = blockRotAct α β (fkmVec a z) i := by
    intro a i
    unfold blockRotAct fkmVec
    simp_rw [sum_fin16_eq_triple]
    by_cases hbi : blk16 i = false
    · simp only [hbi, ↓reduceIte]
      simp_rw [Fintype.sum_bool]
      unfold fkmMat fkmIntMat
      simp only [blk16_mk16, half16_mk16, slot16_mk16, hbi, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    · have hbi_t : blk16 i = true := by cases h : blk16 i <;> simp_all
      simp only [hbi_t, Bool.true_eq_false, ↓reduceIte]
      simp_rw [Fintype.sum_bool]
      unfold fkmMat fkmIntMat
      simp only [blk16_mk16, half16_mk16, slot16_mk16, hbi_t, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun s _ => by ring)
  have hdot : ∀ y w : Fin 16 → ℝ,
      (∑ i : Fin 16, blockRotAct α β y i * blockRotAct α β w i) = ∑ i : Fin 16, y i * w i := by
    intro y w
    have hpol : ∀ u v : Fin 16 → ℝ,
        (∑ i : Fin 16, u i * v i) = (vecNormSq (fun i => u i + v i) - vecNormSq u - vecNormSq v) / 2 := by
      intro u v; unfold vecNormSq
      have hp : ∀ i : Fin 16, (u i + v i) ^ 2 = (u i) ^ 2 + (v i) ^ 2 + 2 * (u i * v i) := fun _ => by ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hlin : (fun i => blockRotAct α β y i + blockRotAct α β w i) =
        blockRotAct α β (fun i => y i + w i) := by
      funext i; unfold blockRotAct; split_ifs <;> ring
    rw [hpol (blockRotAct α β y) (blockRotAct α β w), hlin,
      hnorm_any (fun i => y i + w i), hnorm_any y, hnorm_any w, ← hpol y w]
  have hquad : ∀ a : Fin 5, fkmQuad a (blockRotAct α β z) = fkmQuad a z := by
    intro a; unfold fkmQuad; simp_rw [hcomm a]; exact hdot z (fkmVec a z)
  have hphi : fkmDefiningFunction.val (blockRotAct α β z) = fkmDefiningFunction.val z := by
    rw [fkmDefiningFunction_val, fkmDefiningFunction_val, hnorm_any z]; simp_rw [hquad]
  exact ⟨hnorm_any z, hquad, hphi⟩

/-- Connectedness of the 14-dimensional quartic FKM minimal hypersurface `M¹⁴ ⊂ S¹⁵`. -/
theorem fkmCarrier14_isConnected :
    IsConnected {x : Fin 16 → ℝ | vecNormSq x = 1 ∧ fkmDefiningFunction.val x = 0} := by
  let Sset : Set (Fin 16 → ℝ) := {x : Fin 16 → ℝ | vecNormSq x = 1 ∧ fkmDefiningFunction.val x = 0}
  obtain ⟨hbase_norm, hbase_phi, _, _⟩ := fkmBasepoint14_mem_and_quads
  have hbase_mem : fkmBasepoint14 ∈ Sset := ⟨hbase_norm, hbase_phi⟩
  refine ⟨⟨fkmBasepoint14, hbase_mem⟩, ?_⟩
  intro U V hU hV hUV hU_inter hV_inter
  by_contra hDisj
  -- Swap U and V symmetrically so it suffices to show every x ∈ Sset belongs to the open set containing x₀:
  have hall_same : ∀ (U' V' : Set (Fin 16 → ℝ)),
      IsOpen U' → IsOpen V' → Sset ⊆ U' ∪ V' → ¬ (Sset ∩ (U' ∩ V')).Nonempty →
      ∀ x ∈ Sset, x ∈ U' → fkmBasepoint14 ∈ U' := by
    intro U' V' hU' hV' hUV' hDisj' x hxS hxU'
    obtain ⟨hrp_pos, hrm_pos, hrp_sq, hrm_sq, _, hdiff_r⟩ := rPlus14_rMinus14_props
    have hs7_pos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have hs7_ne : Real.sqrt 7 ≠ 0 := ne_of_gt hs7_pos
    -- Stage 1: Spin(5) alignment of c(x) to (1, 0, 0, 0, 0):
    let c : Fin 5 → ℝ := fun a => (Real.sqrt 7 / 2) * fkmQuad a x
    have hc_unit : vecNormSq c = 1 := by
      unfold vecNormSq; dsimp [c]
      have hp : ∀ a : Fin 5, ((Real.sqrt 7 / 2) * fkmQuad a x) ^ 2 = (7 / 4 : ℝ) * (fkmQuad a x) ^ 2 := by
        intro a
        have hs : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
        calc ((Real.sqrt 7 / 2) * fkmQuad a x) ^ 2 = ((Real.sqrt 7) ^ 2 / 4) * (fkmQuad a x) ^ 2 := by ring
          _ = (7 / 4 : ℝ) * (fkmQuad a x) ^ 2 := by rw [hs]
      simp_rw [hp, ← Finset.mul_sum, fkm_quad_sum_sq hxS.1 hxS.2]; ring
    have hc_quad : ∀ a : Fin 5, fkmQuad a x = (2 / Real.sqrt 7) * c a := by
      intro a; dsimp [c]; field_simp [hs7_ne]
    let e5_0 : Fin 5 → ℝ := stdBasisVec 0
    let e5_1 : Fin 5 → ℝ := stdBasisVec 1
    have he5_0_u : vecNormSq e5_0 = 1 := by
      unfold vecNormSq e5_0 stdBasisVec
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 5))]
      have hoff : ∑ a ∈ Finset.univ.erase (0 : Fin 5), (if a = (0 : Fin 5) then (1 : ℝ) else 0) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
      rw [hoff, add_zero]; simp
    have he5_1_u : vecNormSq e5_1 = 1 := by
      unfold vecNormSq e5_1 stdBasisVec
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 5))]
      have hoff : ∑ a ∈ Finset.univ.erase (1 : Fin 5), (if a = (1 : Fin 5) then (1 : ℝ) else 0) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
      rw [hoff, add_zero]; simp
    have hy1_ex : ∃ y1 ∈ Sset, y1 ∈ U' ∧ ∀ a : Fin 5, fkmQuad a y1 = (2 / Real.sqrt 7) * e5_0 a := by
      by_cases hanti : c = fun a => -e5_0 a
      · have hce1 : c ≠ fun a => -e5_1 a := by
          intro h; have h0 := congrFun h 0; have ha0 := congrFun hanti 0
          dsimp [e5_0, e5_1, stdBasisVec] at h0 ha0; norm_num at h0 ha0; linarith
        have he10 : e5_1 ≠ fun a => -e5_0 a := by
          intro h; have h0 := congrFun h 0; dsimp [e5_0, e5_1, stdBasisVec] at h0; norm_num at h0
        obtain ⟨x1, hx1S, hx1U, hx1q⟩ :=
          spin_align_step rfl hU' hV' hUV' hDisj' hxS hxU' hc_unit he5_1_u hc_quad hce1
        exact spin_align_step rfl hU' hV' hUV' hDisj' hx1S hx1U he5_1_u he5_0_u hx1q he10
      · exact spin_align_step rfl hU' hV' hUV' hDisj' hxS hxU' hc_unit he5_0_u hc_quad hanti
    obtain ⟨y1, hy1S, hy1U, hy1q⟩ := hy1_ex
    -- Stage 2: Right-quaternion align both blocks (b = false, b = true) on half h = false:
    obtain ⟨y2, hy2S, hy2U, hy2q_eq, _, hy2_ff⟩ :=
      rightQuat_align_block rfl hU' hV' hUV' hDisj' false false hy1S hy1U
    obtain ⟨y3, hy3S, hy3U, hy3q_eq, hy3_keep_f, hy3_ft⟩ :=
      rightQuat_align_block rfl hU' hV' hUV' hDisj' true false hy2S hy2U
    have hy3_ff : ∀ s : Fin 4, y3 (mk16 false false s) =
        if s = 0 then Real.sqrt (vecNormSq (fun s' => y1 (mk16 false false s'))) else 0 := by
      intro s
      rw [hy3_keep_f (mk16 false false s) (by simp [blk16_mk16]), hy2_ff s]
    have hy3q : ∀ a : Fin 5, fkmQuad a y3 = (2 / Real.sqrt 7) * e5_0 a := fun a => by
      rw [hy3q_eq a, hy2q_eq a, hy1q a]
    -- Compute r1 = y3 (mk16 false false 0) ≥ 0, r2 = y3 (mk16 false true 0) ≥ 0, r1² + r2² = rPlus14²:
    let r1 := y3 (mk16 false false 0)
    let r2 := y3 (mk16 false true 0)
    have hr1_nn : 0 ≤ r1 := by dsimp [r1]; rw [hy3_ff 0]; simp [Real.sqrt_nonneg]
    have hr2_nn : 0 ≤ r2 := by dsimp [r2]; rw [hy3_ft 0]; simp [Real.sqrt_nonneg]
    have hy3_f_zero : ∀ b : Bool, ∀ s : Fin 4, s ≠ 0 → y3 (mk16 false b s) = 0 := by
      intro b s hs
      cases b
      · rw [hy3_ff s]; simp [hs]
      · rw [hy3_ft s]; simp [hs]
    have hhalf_norms :
        (∑ b : Bool, ∑ s : Fin 4, (y3 (mk16 false b s)) ^ 2) = rPlus14 ^ 2 ∧
        (∑ b : Bool, ∑ s : Fin 4, (y3 (mk16 true b s)) ^ 2) = rMinus14 ^ 2 := by
      have hn3 := hy3S.1
      unfold vecNormSq at hn3
      rw [sum_fin16_eq_triple, Fintype.sum_bool] at hn3
      have hq0_3 := hy3q 0
      dsimp [e5_0, stdBasisVec] at hq0_3
      simp only [mul_one] at hq0_3
      have hq0_exp : fkmQuad 0 y3 =
          (∑ b : Bool, ∑ s : Fin 4, (y3 (mk16 false b s)) ^ 2) -
            (∑ b : Bool, ∑ s : Fin 4, (y3 (mk16 true b s)) ^ 2) := by
        unfold fkmQuad fkmVec
        rw [sum_fin16_eq_triple, Fintype.sum_bool]
        have hpt : ∀ (h b : Bool) (s : Fin 4),
            (∑ j : Fin 16, fkmMat 0 (mk16 h b s) j * y3 j) = (if h then -1 else 1) * y3 (mk16 h b s) := by
          intro h b s
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (mk16 h b s))]
          have hoff : ∑ j ∈ Finset.univ.erase (mk16 h b s), fkmMat 0 (mk16 h b s) j * y3 j = 0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have hne : mk16 h b s ≠ j := (Finset.ne_of_mem_erase hj).symm
            unfold fkmMat fkmIntMat fkmBlockInt
            by_cases hbj : b = blk16 j
            · have hnot : ¬ (h = half16 j ∧ s = slot16 j) := by
                rintro ⟨hh, hs⟩; apply hne; rw [← mk16_eta j, ← hh, ← hbj, ← hs]
              simp [blk16_mk16, half16_mk16, slot16_mk16, hbj, hnot]
            · simp [blk16_mk16, hbj]
          rw [hoff, add_zero]; unfold fkmMat fkmIntMat fkmBlockInt
          cases h <;> simp [blk16_mk16, half16_mk16, slot16_mk16]
        have htrue : (∑ b : Bool, ∑ s : Fin 4, y3 (mk16 true b s) * ∑ j : Fin 16, fkmMat 0 (mk16 true b s) j * y3 j) =
            -(∑ b : Bool, ∑ s : Fin 4, (y3 (mk16 true b s)) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun s _ => ?_); rw [hpt true b s]; simp; ring
        have hfalse : (∑ b : Bool, ∑ s : Fin 4, y3 (mk16 false b s) * ∑ j : Fin 16, fkmMat 0 (mk16 false b s) j * y3 j) =
            ∑ b : Bool, ∑ s : Fin 4, (y3 (mk16 false b s)) ^ 2 := by
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun s _ => ?_))
          rw [hpt false b s]; simp; ring
        rw [htrue, hfalse]; ring
      rw [hq0_exp] at hq0_3
      exact ⟨by linarith [hn3, hq0_3, hrp_sq], by linarith [hn3, hq0_3, hrm_sq]⟩
    have hr12_sq : r1 ^ 2 + r2 ^ 2 = rPlus14 ^ 2 := by
      have h1 := hhalf_norms.1
      rw [Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_four] at h1
      rw [hy3_f_zero true 1 (by decide), hy3_f_zero true 2 (by decide), hy3_f_zero true 3 (by decide),
        hy3_f_zero false 1 (by decide), hy3_f_zero false 2 (by decide), hy3_f_zero false 3 (by decide)] at h1
      dsimp [r1, r2]; linarith
    -- Stage 3: 2x2 block rotation moving (r1, r2) to (rPlus14, 0) on half h = false:
    let u2 : Fin 2 → ℝ := fun k => if k.1 = 0 then 1 else 0
    let v2 : Fin 2 → ℝ := fun k => if k.1 = 0 then r1 / rPlus14 else r2 / rPlus14
    have hu2_unit : vecNormSq u2 = 1 := by unfold vecNormSq u2; rw [Fin.sum_univ_two]; norm_num
    have hv2_unit : vecNormSq v2 = 1 := by
      unfold vecNormSq v2; rw [Fin.sum_univ_two]; dsimp
      rw [div_pow, div_pow, ← add_div, hr12_sq, div_self (ne_of_gt (sq_pos_of_pos hrp_pos))]
    have huv2_ne : u2 ≠ fun k => -v2 k := by
      intro h; have h0 := congrFun h 0; dsimp [u2, v2] at h0
      have hnn : 0 ≤ r1 / rPlus14 := div_nonneg hr1_nn (le_of_lt hrp_pos)
      linarith
    obtain ⟨hc2, hc2_0, hc2_1, hc2_unit, _⟩ := unitChordArc_props hu2_unit hv2_unit huv2_ne
    let γ_rot : ℝ → Fin 16 → ℝ := fun t =>
      blockRotAct (unitChordArc u2 v2 t 0) (unitChordArc u2 v2 t 1) y3
    have hγ_rot_c : ContinuousOn γ_rot (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_pi.mpr (fun i => ?_)
      dsimp [γ_rot]; unfold blockRotAct
      have hc_a : ContinuousOn (fun t => unitChordArc u2 v2 t 0) (Set.Icc 0 1) :=
        (continuous_apply 0).comp_continuousOn hc2
      have hc_b : ContinuousOn (fun t => unitChordArc u2 v2 t 1) (Set.Icc 0 1) :=
        (continuous_apply 1).comp_continuousOn hc2
      by_cases hb : blk16 i = false
      · simp only [hb, ↓reduceIte]; exact (hc_a.mul continuousOn_const).add (hc_b.mul continuousOn_const)
      · simp only [hb]; exact (hc_b.neg.mul continuousOn_const).add (hc_a.mul continuousOn_const)
    have hαβ_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (unitChordArc u2 v2 t 0) ^ 2 + (unitChordArc u2 v2 t 1) ^ 2 = 1 := by
      intro t ht; have hu := hc2_unit t ht; unfold vecNormSq at hu; rwa [Fin.sum_univ_two] at hu
    have hγ_rot_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_rot t ∈ Sset := by
      intro t ht; dsimp [Sset] at hy3S ⊢
      have hpr := blockRotAct_preserves (hαβ_unit t ht) y3
      exact ⟨by rw [hpr.1, hy3S.1], by rw [hpr.2.2, hy3S.2]⟩
    have hγ_rot_0 : γ_rot 0 = y3 := by
      funext i; dsimp [γ_rot]; rw [hc2_0]; unfold blockRotAct; dsimp [u2]
      by_cases hb : blk16 i = false
      · simp only [hb, ↓reduceIte, one_mul, zero_mul, add_zero]
        conv_rhs => rw [← mk16_eta i]; rw [hb]
      · have hbt : blk16 i = true := by cases h : blk16 i <;> simp_all
        simp only [hbt, Bool.true_eq_false, ↓reduceIte, neg_zero, zero_mul, one_mul, zero_add]
        conv_rhs => rw [← mk16_eta i]; rw [hbt]
    let y4 := γ_rot 1
    have hy4S : y4 ∈ Sset := hγ_rot_mem 1 ⟨zero_le_one, le_refl 1⟩
    have hy4U : y4 ∈ U' :=
      same_open_of_arc hU' hV' hUV' hDisj' γ_rot hγ_rot_c hγ_rot_0 rfl hγ_rot_mem hy3U
    have hy4q : ∀ a : Fin 5, fkmQuad a y4 = (2 / Real.sqrt 7) * e5_0 a := by
      intro a; dsimp [y4, γ_rot]
      rw [(blockRotAct_preserves (hαβ_unit 1 ⟨zero_le_one, le_refl 1⟩) y3).2.1 a, hy3q a]
    -- Evaluate y4 on half h = false:
    have hy4_false : ∀ (b : Bool) (s : Fin 4),
        y4 (mk16 false b s) = if b = false ∧ s = 0 then rPlus14 else 0 := by
      intro b s
      dsimp [y4, γ_rot]; rw [hc2_1]; unfold blockRotAct
      simp only [blk16_mk16, half16_mk16, slot16_mk16]
      dsimp [v2]
      by_cases hs0 : s = 0
      · subst hs0
        cases b
        · simp only [↓reduceIte, true_and]
          change (r1 / rPlus14) * r1 + (r2 / rPlus14) * r2 = rPlus14
          field_simp [ne_of_gt hrp_pos]; linarith [hr12_sq]
        · simp only [Bool.true_eq_false, ↓reduceIte, false_and]
          change -(r2 / rPlus14) * r1 + (r1 / rPlus14) * r2 = 0
          ring
      · simp only [hs0, and_false, ↓reduceIte]
        rw [hy3_f_zero false s hs0, hy3_f_zero true s hs0]
        split_ifs <;> ring
    -- Deduce y4 (mk16 true false s) = 0 for all s : Fin 4 from fkmQuad 1..4 y4 = 0:
    have hy4_tf_zero : ∀ s : Fin 4, y4 (mk16 true false s) = 0 := by
      intro s
      have hquad_14 : ∀ a : Fin 5, a ≠ 0 →
          (∑ s : Fin 4, (fkmBlockInt a false 0 true s : ℝ) * y4 (mk16 true false s)) = 0 := by
        intro a ha
        have hqa := hy4q a
        have he0a : e5_0 a = 0 := by dsimp [e5_0, stdBasisVec]; simp [ha]
        rw [he0a, mul_zero] at hqa
        unfold fkmQuad fkmVec at hqa
        simp_rw [sum_fin16_eq_triple] at hqa
        have hsplit :
            (∑ h : Bool, ∑ b : Bool, ∑ s : Fin 4,
              y4 (mk16 h b s) * ∑ h2 : Bool, ∑ b2 : Bool, ∑ s2 : Fin 4,
                fkmMat a (mk16 h b s) (mk16 h2 b2 s2) * y4 (mk16 h2 b2 s2)) =
            2 * rPlus14 * ∑ s : Fin 4, (fkmBlockInt a false 0 true s : ℝ) * y4 (mk16 true false s) := by
          -- Note fkmMat a has zero diagonal in h (`hi = hj ⟹ fkmBlockInt a hi si hj sj = 0` for a ≠ 0)
          have hdiag_h : ∀ (a' : Fin 5), a' ≠ 0 → ∀ (h : Bool) (s1 s2 : Fin 4),
              fkmBlockInt a' h s1 h s2 = 0 := by decide
          simp_rw [Fintype.sum_bool]
          unfold fkmMat fkmIntMat
          simp only [blk16_mk16, half16_mk16, slot16_mk16, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
          simp_rw [hdiag_h a ha, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
          simp_rw [hy4_false]
          simp_rw [Fin.sum_univ_four]
          simp only [Bool.true_eq_false, false_and, true_and, ↓reduceIte]
          have h01 : ((0 : Fin 4) = 1) = False := by decide
          have h02 : ((0 : Fin 4) = 2) = False := by decide
          have h03 : ((0 : Fin 4) = 3) = False := by decide
          have h10 : ((1 : Fin 4) = 0) = False := by decide
          have h20 : ((2 : Fin 4) = 0) = False := by decide
          have h30 : ((3 : Fin 4) = 0) = False := by decide
          simp only [h10, h20, h30, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
          rw [fkmBlockInt_symm a true 0 false 0, fkmBlockInt_symm a true 1 false 0,
            fkmBlockInt_symm a true 2 false 0, fkmBlockInt_symm a true 3 false 0]
          ring
        rw [hsplit] at hqa
        have hrp2_ne : 2 * rPlus14 ≠ 0 := ne_of_gt (mul_pos two_pos hrp_pos)
        exact (mul_eq_zero.mp hqa).resolve_left hrp2_ne
      rcases s with ⟨sv, hsv⟩
      have hc : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · have h1 := hquad_14 1 (by decide)
        rw [Fin.sum_univ_four] at h1; unfold fkmBlockInt at h1; dsimp at h1; norm_num at h1
        have heq : (⟨0, hsv⟩ : Fin 4) = 0 := rfl; rw [heq]; linarith
      · have h2 := hquad_14 2 (by decide)
        rw [Fin.sum_univ_four] at h2; unfold fkmBlockInt quatImgInt at h2; dsimp at h2; norm_num at h2
        have heq : (⟨1, hsv⟩ : Fin 4) = 1 := rfl; rw [heq]; linarith
      · have h3 := hquad_14 3 (by decide)
        rw [Fin.sum_univ_four] at h3; unfold fkmBlockInt quatImgInt at h3; dsimp at h3; norm_num at h3
        have heq : (⟨2, hsv⟩ : Fin 4) = 2 := rfl; rw [heq]; linarith
      · have h4 := hquad_14 4 (by decide)
        rw [Fin.sum_univ_four] at h4; unfold fkmBlockInt quatImgInt at h4; dsimp at h4; norm_num at h4
        have heq : (⟨3, hsv⟩ : Fin 4) = 3 := rfl; rw [heq]; linarith
    -- Stage 4: Final right-quaternion alignment on block b = true, half h = true:
    obtain ⟨y5, hy5S, hy5U, _, hy5_keep_f, hy5_tt⟩ :=
      rightQuat_align_block rfl hU' hV' hUV' hDisj' true true hy4S hy4U
    -- Show y5 = fkmBasepoint14!
    have hy4_tt_norm : vecNormSq (fun s => y4 (mk16 true true s)) = rMinus14 ^ 2 := by
      have hn4 := hy4S.1
      unfold vecNormSq at hn4 ⊢
      rw [sum_fin16_eq_triple, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hn4
      simp_rw [hy4_tf_zero, hy4_false, Fin.sum_univ_four] at hn4
      have h10 : ((1 : Fin 4) = 0) = False := by decide
      have h20 : ((2 : Fin 4) = 0) = False := by decide
      have h30 : ((3 : Fin 4) = 0) = False := by decide
      simp only [Bool.true_eq_false, false_and, true_and, h10, h20, h30, ↓reduceIte] at hn4
      rw [Fin.sum_univ_four]
      linarith [hn4, hrp_sq, hrm_sq]
    have hy5_eq_base : y5 = fkmBasepoint14 := by
      funext i
      rw [← mk16_eta i]
      cases hh : half16 i <;> cases hb : blk16 i
      · -- (false, false, s)
        rw [hy5_keep_f _ (by simp [blk16_mk16]), hy4_false false (slot16 i)]
        unfold fkmBasepoint14
        by_cases hs0 : slot16 i = 0
        · rw [hs0]; simp
        · have hne0 : mk16 false false (slot16 i) ≠ mk16 false false 0 := by
            intro h; apply hs0; have := congrArg slot16 h; simpa [slot16_mk16] using this
          have hne12 : mk16 false false (slot16 i) ≠ mk16 true true 0 := by
            intro h; have := congrArg half16 h; simp [half16_mk16] at this
          simp [hs0, hne0, hne12]
      · -- (false, true, s): rightQuatAct true maps 0 to 0!
        have hz_ft : ∀ s' : Fin 4, y4 (mk16 false true s') = 0 := fun s' => by
          rw [hy4_false true s']; simp
        -- wait: hy5_tt only describes half true; for (false, true), use vecNormSq y5 = 1!
        -- Even simpler: compute vecNormSq y5 from known entries!
        have hn5 := hy5S.1
        unfold vecNormSq at hn5
        rw [sum_fin16_eq_triple, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hn5
        have hff5 : ∀ s' : Fin 4, y5 (mk16 false false s') = if s' = 0 then rPlus14 else 0 := fun s' => by
          rw [hy5_keep_f _ (by simp [blk16_mk16]), hy4_false false s']; simp
        have htf5 : ∀ s' : Fin 4, y5 (mk16 true false s') = 0 := fun s' => by
          rw [hy5_keep_f _ (by simp [blk16_mk16]), hy4_tf_zero s']
        have htt5 : ∀ s' : Fin 4, y5 (mk16 true true s') = if s' = 0 then rMinus14 else 0 := fun s' => by
          rw [hy5_tt s', hy4_tt_norm, Real.sqrt_sq (le_of_lt hrm_pos)]
        simp_rw [hff5, htf5, htt5, Fin.sum_univ_four] at hn5
        have h10 : ((1 : Fin 4) = 0) = False := by decide
        have h20 : ((2 : Fin 4) = 0) = False := by decide
        have h30 : ((3 : Fin 4) = 0) = False := by decide
        simp only [h10, h20, h30, ↓reduceIte] at hn5
        have hsum_ft0 : (∑ s' : Fin 4, (y5 (mk16 false true s')) ^ 2) = 0 := by
          rw [Fin.sum_univ_four]
          linarith [hn5, hrp_sq, hrm_sq]
        have hsq_le : (y5 (mk16 false true (slot16 i))) ^ 2 ≤ ∑ s' : Fin 4, (y5 (mk16 false true s')) ^ 2 :=
          Finset.single_le_sum (f := fun l => (y5 (mk16 false true l)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (slot16 i))
        have hval0 : y5 (mk16 false true (slot16 i)) = 0 := by
          rw [hsum_ft0] at hsq_le; nlinarith [sq_nonneg (y5 (mk16 false true (slot16 i)))]
        rw [hval0]; unfold fkmBasepoint14
        have hne0 : mk16 false true (slot16 i) ≠ mk16 false false 0 := by
          intro h; have := congrArg blk16 h; simp [blk16_mk16] at this
        have hne12 : mk16 false true (slot16 i) ≠ mk16 true true 0 := by
          intro h; have := congrArg half16 h; simp [half16_mk16] at this
        simp [hne0, hne12]
      · -- (true, false, s)
        rw [hy5_keep_f _ (by simp [blk16_mk16]), hy4_tf_zero (slot16 i)]
        unfold fkmBasepoint14
        have hne0 : mk16 true false (slot16 i) ≠ mk16 false false 0 := by
          intro h; have := congrArg half16 h; simp [half16_mk16] at this
        have hne12 : mk16 true false (slot16 i) ≠ mk16 true true 0 := by
          intro h; have := congrArg blk16 h; simp [blk16_mk16] at this
        simp [hne0, hne12]
      · -- (true, true, s)
        rw [hy5_tt (slot16 i), hy4_tt_norm, Real.sqrt_sq (le_of_lt hrm_pos)]
        unfold fkmBasepoint14
        have hne0 : mk16 true true (slot16 i) ≠ mk16 false false 0 := by
          intro h; have := congrArg half16 h; simp [half16_mk16] at this
        by_cases hs0 : slot16 i = 0
        · have hne00 : mk16 true true 0 ≠ mk16 false false 0 := by decide
          rw [hs0]; simp [hne00]
        · have hne12 : mk16 true true (slot16 i) ≠ mk16 true true 0 := by
            intro h; apply hs0; have := congrArg slot16 h; simpa [slot16_mk16] using this
          simp [hs0, hne0, hne12]
    rwa [← hy5_eq_base]
  obtain ⟨xU, hxUS, hxUU⟩ := hU_inter
  obtain ⟨xV, hxVS, hxVV⟩ := hV_inter
  have hbaseU : fkmBasepoint14 ∈ U := hall_same U V hU hV hUV hDisj xU hxUS hxUU
  have hUV_sw : Sset ⊆ V ∪ U := fun z hz => (hUV hz).symm
  have hDisj_sw : ¬ (Sset ∩ (V ∩ U)).Nonempty := by
    rintro ⟨z, hzS, hzV, hzU⟩; exact hDisj ⟨z, hzS, hzU, hzV⟩
  have hbaseV : fkmBasepoint14 ∈ V := hall_same V U hV hU hUV_sw hDisj_sw xV hxVS hxVV
  exact hDisj ⟨fkmBasepoint14, hbase_mem, hbaseU, hbaseV⟩

/-- The 14-dimensional closed connected embedded quartic Ferus-Karcher-Münzner minimal hypersurface
`M¹⁴ ⊂ S¹⁵` (`g = 4`, multiplicities `(4, 3)`). -/
noncomputable def fkmMinimalHypersurface14 : EmbeddedMinimalSphereHypersurface 14 where
  Phi := fkmDefiningFunction
  hDim := by decide
  hConnected := fkmCarrier14_isConnected
  hRegular := fun x hx1 hx0 => by
    rw [fkm_sphereGradientVec_normSq hx1 hx0]; norm_num
  hMinimal := fun x hx1 hx0 => fkm_scaledMeanCurvature_zero hx1 hx0

/-! ## Section 4: Non-Simons / Non-Chen Curvature Certificates & Spectral Pinching on `M¹⁴` -/

private lemma sqrt3_and_sqrt7_rational_bounds :
    (173 / 100 : ℝ) < Real.sqrt 3 ∧
    Real.sqrt 7 < (53 / 20 : ℝ) ∧
    Real.sqrt (768 / 49 : ℝ) = (16 / 7 : ℝ) * Real.sqrt 3 := by
  have hs3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
    have hsq : (173 / 100 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hs7 : Real.sqrt 7 < (53 / 20 : ℝ) := by
    have hsq : (Real.sqrt 7) ^ 2 < (53 / 20 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 7]
  have hG : Real.sqrt (768 / 49 : ℝ) = (16 / 7 : ℝ) * Real.sqrt 3 := by
    have hrhs_nn : 0 ≤ (16 / 7 : ℝ) * Real.sqrt 3 := by positivity
    have hsq : ((16 / 7 : ℝ) * Real.sqrt 3) ^ 2 = (768 / 49 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← hsq, Real.sqrt_sq hrhs_nn]
  exact ⟨hs3, hs7, hG⟩

/-- Diagonal shape-operator evaluation on the imaginary quaternionic tangent directions
`u_s = stdBasisVec (mk16 true true s)` (`s ≠ 0`) at `fkmBasepoint14`:
`‖P_{x₀} u_s‖² = 1` and `⟨u_s, A_{x₀} u_s⟩ = -(2 + √7) / √3`. -/
private lemma fkm14_basepoint_imag_principal_curvature {s : Fin 4} (hs : s ≠ 0) :
    let x₀ := fkmBasepoint14
    let u := stdBasisVec (mk16 true true s)
    vecNormSq (fun i => ∑ j : Fin 16,
      tangentialProjectorEntry fkmMinimalHypersurface14.Phi x₀ i j * u j) = 1 ∧
    shapeOperatorEntry fkmMinimalHypersurface14.Phi x₀ (mk16 true true s) (mk16 true true s) =
      -(2 + Real.sqrt 7) / Real.sqrt 3 ∧
    (∑ i : Fin 16, ∑ j : Fin 16,
      u i * shapeOperatorEntry fkmMinimalHypersurface14.Phi x₀ i j * u j) =
      -(2 + Real.sqrt 7) / Real.sqrt 3 := by
  dsimp only
  obtain ⟨hx1, hx0, hq0, hqa⟩ := fkmBasepoint14_mem_and_quads
  have hPhi_eq : fkmMinimalHypersurface14.Phi = fkmDefiningFunction := rfl
  rw [hPhi_eq]
  let idx : Fin 16 := mk16 true true s
  have hne0 : idx ≠ mk16 false false 0 := by
    intro h; have := congrArg half16 h; simp [idx, half16_mk16] at this
  have hne12 : idx ≠ mk16 true true 0 := by
    intro h; apply hs; have := congrArg slot16 h; simpa [idx, slot16_mk16] using this
  have hx_idx : fkmBasepoint14 idx = 0 := by
    unfold fkmBasepoint14; simp [hne0, hne12]
  have hfkmVec_idx : ∀ a : Fin 5, fkmVec a fkmBasepoint14 idx = 0 := by
    intro a; unfold fkmVec
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj0 : j = mk16 false false 0
    · subst hj0
      have hblk_ne : blk16 idx ≠ blk16 (mk16 false false 0) := by simp [idx, blk16_mk16]
      unfold fkmMat fkmIntMat; simp [hblk_ne]
    · by_cases hj12 : j = mk16 true true 0
      · subst hj12
        unfold fkmMat fkmIntMat
        simp only [idx, blk16_mk16, half16_mk16, slot16_mk16, ↓reduceIte]
        have hzero : fkmBlockInt a true s true 0 = 0 := by
          rcases a with ⟨av, hav⟩
          have hc : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 ∨ av = 4 := by omega
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> { unfold fkmBlockInt; simp [hs] }
        rw [hzero]; simp
      · have hjz : fkmBasepoint14 j = 0 := by unfold fkmBasepoint14; simp [hj0, hj12]
        rw [hjz, mul_zero]
  have hn_idx : sphereUnitNormalVec fkmDefiningFunction fkmBasepoint14 idx = 0 := by
    unfold sphereUnitNormalVec
    rw [fkm_sphereGradientVec_eq hx1 hx0 idx, fkmDefiningFunction_grad, hx_idx]
    simp_rw [hfkmVec_idx, mul_zero, Finset.sum_const_zero]; simp
  have hP_col : ∀ i : Fin 16,
      tangentialProjectorEntry fkmDefiningFunction fkmBasepoint14 i idx = stdBasisVec idx i := by
    intro i; unfold tangentialProjectorEntry stdBasisVec
    rw [hx_idx, hn_idx, mul_zero, mul_zero, sub_zero, sub_zero]
  have hPu : ∀ i : Fin 16,
      (∑ j : Fin 16, tangentialProjectorEntry fkmDefiningFunction fkmBasepoint14 i j *
        stdBasisVec idx j) = stdBasisVec idx i := by
    intro i; rw [sum_stdBasisVec_mul, hP_col i]
  have hPu_norm :
      vecNormSq (fun i => ∑ j : Fin 16,
        tangentialProjectorEntry fkmDefiningFunction fkmBasepoint14 i j * stdBasisVec idx j) = 1 := by
    unfold vecNormSq; simp_rw [hPu]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
    have hoff : ∑ i ∈ Finset.univ.erase idx, (stdBasisVec idx i) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i hi => by unfold stdBasisVec; simp [Finset.ne_of_mem_erase hi])
    rw [hoff, add_zero]; unfold stdBasisVec; simp
  have hhess_diag :
      fkmDefiningFunction.hess fkmBasepoint14 idx idx = (32 / 7 : ℝ) + 16 / Real.sqrt 7 := by
    rw [fkmDefiningFunction_hess, hx1, hx_idx]
    simp_rw [hfkmVec_idx, mul_zero, Finset.sum_const_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 5))]
    have hoff : ∑ a ∈ Finset.univ.erase (0 : Fin 5),
        fkmQuad a fkmBasepoint14 * fkmMat a idx idx = 0 :=
      Finset.sum_eq_zero (fun a ha => by rw [hqa a (Finset.ne_of_mem_erase ha), zero_mul])
    rw [hoff, add_zero, hq0]
    have hm0 : fkmMat 0 idx idx = -1 := by
      unfold fkmMat fkmIntMat fkmBlockInt; simp [idx, blk16_mk16, half16_mk16, slot16_mk16]
    rw [hm0]; simp; ring
  have hA_diag :
      shapeOperatorEntry (m := 14) fkmDefiningFunction fkmBasepoint14 idx idx =
        -(2 + Real.sqrt 7) / Real.sqrt 3 := by
    unfold shapeOperatorEntry
    rw [fkm_grad_dot_self hx1 hx0, zero_mul, add_zero, fkm_sphereGradientVec_normSq hx1 hx0,
      sqrt3_and_sqrt7_rational_bounds.2.2]
    have hPsym : ∀ i j, tangentialProjectorEntry fkmDefiningFunction fkmBasepoint14 i j =
        tangentialProjectorEntry fkmDefiningFunction fkmBasepoint14 j i := by
      intro i j; unfold tangentialProjectorEntry
      by_cases hij : i = j <;> simp [hij, eq_comm, mul_comm]
    have hP_row : ∀ k : Fin 16,
        tangentialProjectorEntry fkmDefiningFunction fkmBasepoint14 idx k = stdBasisVec idx k :=
      fun k => (hPsym idx k).trans (hP_col k)
    simp_rw [hP_row, hP_col]
    have hsum2 :
        (∑ k : Fin 16, ∑ l : Fin 16,
          stdBasisVec idx k * fkmDefiningFunction.hess fkmBasepoint14 k l * stdBasisVec idx l) =
        fkmDefiningFunction.hess fkmBasepoint14 idx idx := by
      have hl : ∀ k : Fin 16,
          (∑ l : Fin 16,
            stdBasisVec idx k * fkmDefiningFunction.hess fkmBasepoint14 k l * stdBasisVec idx l) =
          fkmDefiningFunction.hess fkmBasepoint14 k idx * stdBasisVec idx k := by
        intro k; rw [sum_stdBasisVec_mul]; ring
      simp_rw [hl]; rw [sum_stdBasisVec_mul]
    rw [hsum2, hhess_diag]
    have hs7_pos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs7_sq : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    field_simp [ne_of_gt hs7_pos, ne_of_gt hs3_pos]
    nlinarith [hs7_sq]
  have hquad_u :
      (∑ i : Fin 16, ∑ j : Fin 16,
        stdBasisVec idx i * shapeOperatorEntry (m := 14) fkmDefiningFunction fkmBasepoint14 i j *
          stdBasisVec idx j) =
      shapeOperatorEntry (m := 14) fkmDefiningFunction fkmBasepoint14 idx idx := by
    have hj : ∀ i : Fin 16,
        (∑ j : Fin 16,
          stdBasisVec idx i * shapeOperatorEntry (m := 14) fkmDefiningFunction fkmBasepoint14 i j *
            stdBasisVec idx j) =
        shapeOperatorEntry (m := 14) fkmDefiningFunction fkmBasepoint14 i idx * stdBasisVec idx i := by
      intro i; rw [sum_stdBasisVec_mul]; ring
    simp_rw [hj]; rw [sum_stdBasisVec_mul]
  exact ⟨hPu_norm, hA_diag, hquad_u.trans hA_diag⟩

/-- **Non-Simons & Non-Chen Curvature Certificate on `fkmMinimalHypersurface14`**:
At `x₀ = fkmBasepoint14` and unit tangent vector `u₀ = stdBasisVec (mk16 true true 1)` (`= e₁₃`):
1. `‖P_{x₀} u₀‖² = 1` and `⟨u₀, A_{x₀} u₀⟩ = -(2 + √7) / √3`,
2. `14 < 2 * ⟨u₀, A_{x₀} u₀⟩²` (directly violating Ruihan Chen `arXiv:2611.26893v2` Section 7
   Proposition 7.1's symmetric pinching hypothesis `2 max_M ‖A‖_op² ≤ 14`),
3. `14 < shapeOperatorFrobSq fkmMinimalHypersurface14.Phi x₀` (strictly exceeding Simons'
   symmetric Frobenius threshold `|A|_F² ≤ 14`, proving that `fkmMinimalHypersurface14` is neither
   totally geodesic nor any Clifford product `Σ_{p, 14-p}`). -/
theorem fkm14_violates_simons_and_chen_pinching :
    let x₀ := fkmBasepoint14
    let u₀ := stdBasisVec (mk16 true true 1)
    vecNormSq x₀ = 1 ∧
    fkmMinimalHypersurface14.Phi.val x₀ = 0 ∧
    vecNormSq (fun i => ∑ j : Fin 16,
      tangentialProjectorEntry fkmMinimalHypersurface14.Phi x₀ i j * u₀ j) = 1 ∧
    (∑ i : Fin 16, ∑ j : Fin 16,
      u₀ i * shapeOperatorEntry fkmMinimalHypersurface14.Phi x₀ i j * u₀ j) =
      -(2 + Real.sqrt 7) / Real.sqrt 3 ∧
    (14 : ℝ) < 2 * (∑ i : Fin 16, ∑ j : Fin 16,
      u₀ i * shapeOperatorEntry fkmMinimalHypersurface14.Phi x₀ i j * u₀ j) ^ 2 ∧
    (14 : ℝ) < shapeOperatorFrobSq fkmMinimalHypersurface14.Phi x₀ := by
  dsimp only
  obtain ⟨hx1, hx0, _, _⟩ := fkmBasepoint14_mem_and_quads
  obtain ⟨hPu1, hAdiag1, hAq1⟩ := fkm14_basepoint_imag_principal_curvature (s := 1) (by decide)
  obtain ⟨_, hAdiag2, _⟩ := fkm14_basepoint_imag_principal_curvature (s := 2) (by decide)
  have hsq_val : (-(2 + Real.sqrt 7) / Real.sqrt 3) ^ 2 = (11 + 4 * Real.sqrt 7) / 3 := by
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hnum : (-(2 + Real.sqrt 7)) ^ 2 = 11 + 4 * Real.sqrt 7 := by
      have hs7_sq : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      nlinarith [hs7_sq]
    rw [hnum]
  have hgt7 : (14 : ℝ) < 2 * (-(2 + Real.sqrt 7) / Real.sqrt 3) ^ 2 := by
    rw [hsq_val]
    have h5_lt : (5 : ℝ) < 2 * Real.sqrt 7 := by
      have h1 : (5 : ℝ) ^ 2 < (2 * Real.sqrt 7) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 7]
    linarith
  have hfrob_gt : (14 : ℝ) < shapeOperatorFrobSq fkmMinimalHypersurface14.Phi fkmBasepoint14 := by
    unfold shapeOperatorFrobSq
    let i1 : Fin 16 := mk16 true true 1
    let i2 : Fin 16 := mk16 true true 2
    have hi12 : i1 ≠ i2 := by decide
    have hrow_le : ∀ i : Fin 16,
        (shapeOperatorEntry fkmMinimalHypersurface14.Phi fkmBasepoint14 i i) ^ 2 ≤
          ∑ j : Fin 16, (shapeOperatorEntry fkmMinimalHypersurface14.Phi fkmBasepoint14 i j) ^ 2 :=
      fun i => Finset.single_le_sum
        (f := fun j => (shapeOperatorEntry fkmMinimalHypersurface14.Phi fkmBasepoint14 i j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1)]
    have hmem2 : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i1) _ hmem2]
    have hrest_nn :
        0 ≤ ∑ i ∈ (Finset.univ.erase i1).erase i2,
          ∑ j : Fin 16, (shapeOperatorEntry fkmMinimalHypersurface14.Phi fkmBasepoint14 i j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have h1 := hrow_le i1
    have h2 := hrow_le i2
    dsimp [i1, i2] at h1 h2
    rw [hAdiag1] at h1
    rw [hAdiag2] at h2
    linarith [h1, h2, hrest_nn, hgt7]
  exact ⟨hx1, hx0, hPu1, hAq1, by rwa [hAq1], hfrob_gt⟩

/-- **Asymmetric Principal-Curvature Bounds `[-27 / 10, 23 / 10]` Across All of `M¹⁴ ⊂ S¹⁵`**:
At every `x ∈ fkmMinimalHypersurface14.carrierSet` (`vecNormSq x = 1`, `Φ(x) = 0`) and every
`u : Fin 16 → ℝ`,
`-(27 / 10 : ℝ) * ‖P_x u‖² ≤ ⟨u, A_x u⟩ ≤ (23 / 10 : ℝ) * ‖P_x u‖²`. -/
theorem fkm14_asymmetric_principal_curvature_bounds
    {x : Fin 16 → ℝ} (hx1 : vecNormSq x = 1)
    (hx0 : fkmMinimalHypersurface14.Phi.val x = 0) (u : Fin 16 → ℝ) :
    -(27 / 10 : ℝ) * vecNormSq (fun i => ∑ j : Fin 16,
        tangentialProjectorEntry fkmMinimalHypersurface14.Phi x i j * u j) ≤
      (∑ i : Fin 16, ∑ j : Fin 16,
        u i * shapeOperatorEntry fkmMinimalHypersurface14.Phi x i j * u j) ∧
    (∑ i : Fin 16, ∑ j : Fin 16,
      u i * shapeOperatorEntry fkmMinimalHypersurface14.Phi x i j * u j) ≤
      (23 / 10 : ℝ) * vecNormSq (fun i => ∑ j : Fin 16,
        tangentialProjectorEntry fkmMinimalHypersurface14.Phi x i j * u j) := by
  have hPhi_eq : fkmMinimalHypersurface14.Phi = fkmDefiningFunction := rfl
  rw [hPhi_eq] at hx0 ⊢
  obtain ⟨hs3_lo, hs7_hi, hG_eq⟩ := sqrt3_and_sqrt7_rational_bounds
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := by linarith
  have hs7_pos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hq := fkm_quad_sum_sq hx1 hx0
  have hreg : 0 < vecNormSq (sphereGradientVec fkmDefiningFunction x) := by
    rw [fkm_sphereGradientVec_normSq hx1 hx0]; norm_num
  obtain ⟨hPsym, hPx, hPn, _, _⟩ := tangentialProjector_basic_props fkmDefiningFunction hx1 hreg
  let w : Fin 16 → ℝ := fun i => ∑ j : Fin 16, tangentialProjectorEntry fkmDefiningFunction x i j * u j
  have hwx : (∑ i : Fin 16, x i * w i) = 0 := by
    dsimp [w]
    have h1 : (∑ i : Fin 16, x i * ∑ j : Fin 16, tangentialProjectorEntry fkmDefiningFunction x i j * u j) =
        ∑ j : Fin 16, (∑ i : Fin 16, tangentialProjectorEntry fkmDefiningFunction x j i * x i) * u j := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hPsym i j]; ring
    rw [h1]; simp_rw [hPx, zero_mul, Finset.sum_const_zero]
  have hwn : (∑ i : Fin 16, sphereUnitNormalVec fkmDefiningFunction x i * w i) = 0 := by
    dsimp [w]
    have h1 : (∑ i : Fin 16, sphereUnitNormalVec fkmDefiningFunction x i *
          ∑ j : Fin 16, tangentialProjectorEntry fkmDefiningFunction x i j * u j) =
        ∑ j : Fin 16, (∑ i : Fin 16, tangentialProjectorEntry fkmDefiningFunction x j i *
          sphereUnitNormalVec fkmDefiningFunction x i) * u j := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hPsym i j]; ring
    rw [h1]; simp_rw [hPn, zero_mul, Finset.sum_const_zero]
  let s : Fin 5 → ℝ := fun a => ∑ i : Fin 16, fkmVec a x i * w i
  have hqs_zero : (∑ a : Fin 5, fkmQuad a x * s a) = 0 := by
    have hwg : (∑ i : Fin 16, sphereGradientVec fkmDefiningFunction x i * w i) = 0 := by
      have hG_ne : Real.sqrt (vecNormSq (sphereGradientVec fkmDefiningFunction x)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hreg)
      have hp : ∀ i : Fin 16,
          sphereGradientVec fkmDefiningFunction x i * w i =
            Real.sqrt (vecNormSq (sphereGradientVec fkmDefiningFunction x)) *
              (sphereUnitNormalVec fkmDefiningFunction x i * w i) := by
        intro i; unfold sphereUnitNormalVec; field_simp [hG_ne]
      simp_rw [hp, ← Finset.mul_sum, hwn, mul_zero]
    have hp : ∀ i : Fin 16,
        sphereGradientVec fkmDefiningFunction x i * w i =
          (32 / 7 : ℝ) * (x i * w i) - 8 * ∑ a : Fin 5, fkmQuad a x * (fkmVec a x i * w i) := by
      intro i
      rw [fkm_sphereGradientVec_eq hx1 hx0 i, fkmDefiningFunction_grad, hx1]
      have hs : (∑ a : Fin 5, fkmQuad a x * fkmVec a x i) * w i =
          ∑ a : Fin 5, fkmQuad a x * (fkmVec a x i * w i) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum] at hwg
    rw [hwx, mul_zero, zero_sub] at hwg
    have hsw : (∑ i : Fin 16, ∑ a : Fin 5, fkmQuad a x * (fkmVec a x i * w i)) =
        ∑ a : Fin 5, fkmQuad a x * s a := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
    rw [hsw] at hwg; linarith
  -- Express `√3 * ⟨u, A_x u⟩` in terms of `w` and `s`:
  have hs3_Aq :
      Real.sqrt 3 * (∑ i : Fin 16, ∑ j : Fin 16,
          u i * shapeOperatorEntry (m := 14) fkmDefiningFunction x i j * u j) =
        -2 * vecNormSq w + (7 / 2 : ℝ) * (∑ i : Fin 16, w i * fkmRVec x w i) +
          7 * (∑ a : Fin 5, (s a) ^ 2) := by
    have hAq_raw :
        (∑ i : Fin 16, ∑ j : Fin 16,
          u i * shapeOperatorEntry (m := 14) fkmDefiningFunction x i j * u j) =
        -(∑ k : Fin 16, ∑ l : Fin 16, w k * fkmDefiningFunction.hess x k l * w l) /
          ((16 / 7 : ℝ) * Real.sqrt 3) := by
      have hp : ∀ i j : Fin 16,
          u i * shapeOperatorEntry (m := 14) fkmDefiningFunction x i j * u j =
            (-(∑ k : Fin 16, ∑ l : Fin 16,
                (tangentialProjectorEntry fkmDefiningFunction x k i * u i) *
                  fkmDefiningFunction.hess x k l *
                  (tangentialProjectorEntry fkmDefiningFunction x l j * u j))) /
              ((16 / 7 : ℝ) * Real.sqrt 3) := by
        intro i j; unfold shapeOperatorEntry
        rw [fkm_grad_dot_self hx1 hx0, zero_mul, add_zero,
          fkm_sphereGradientVec_normSq hx1 hx0, hG_eq]
        have hdiv : ∀ a b c d : ℝ, a * (b / c) * d = (a * b * d) / c := fun _ _ _ _ => by ring
        rw [hdiv]
        congr 1
        have h1 :
            u i * (-(∑ k : Fin 16, ∑ l : Fin 16,
              tangentialProjectorEntry fkmDefiningFunction x i k *
                fkmDefiningFunction.hess x k l *
                tangentialProjectorEntry fkmDefiningFunction x l j)) * u j =
            -(∑ k : Fin 16, ∑ l : Fin 16,
              (tangentialProjectorEntry fkmDefiningFunction x k i * u i) *
                fkmDefiningFunction.hess x k l *
                (tangentialProjectorEntry fkmDefiningFunction x l j * u j)) := by
          have hk :
              (∑ k : Fin 16, ∑ l : Fin 16,
                (tangentialProjectorEntry fkmDefiningFunction x k i * u i) *
                  fkmDefiningFunction.hess x k l *
                  (tangentialProjectorEntry fkmDefiningFunction x l j * u j)) =
              u i * (∑ k : Fin 16, ∑ l : Fin 16,
                tangentialProjectorEntry fkmDefiningFunction x i k *
                  fkmDefiningFunction.hess x k l *
                  tangentialProjectorEntry fkmDefiningFunction x l j) * u j := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [hPsym k i]; ring
          linarith
        exact h1
      simp_rw [hp, div_eq_mul_inv]
      simp_rw [← Finset.sum_mul]
      congr 1
      simp_rw [Finset.sum_neg_distrib]
      congr 1
      have h4 :
          (∑ i : Fin 16, ∑ j : Fin 16, ∑ k : Fin 16, ∑ l : Fin 16,
            (tangentialProjectorEntry fkmDefiningFunction x k i * u i) *
              fkmDefiningFunction.hess x k l *
              (tangentialProjectorEntry fkmDefiningFunction x l j * u j)) =
          ∑ k : Fin 16, ∑ l : Fin 16, w k * fkmDefiningFunction.hess x k l * w l := by
        calc
          (∑ i : Fin 16, ∑ j : Fin 16, ∑ k : Fin 16, ∑ l : Fin 16,
              (tangentialProjectorEntry fkmDefiningFunction x k i * u i) *
                fkmDefiningFunction.hess x k l *
                (tangentialProjectorEntry fkmDefiningFunction x l j * u j))
            = ∑ i : Fin 16, ∑ k : Fin 16, ∑ j : Fin 16, ∑ l : Fin 16,
                (tangentialProjectorEntry fkmDefiningFunction x k i * u i) *
                  fkmDefiningFunction.hess x k l *
                  (tangentialProjectorEntry fkmDefiningFunction x l j * u j) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ k : Fin 16, ∑ i : Fin 16, ∑ l : Fin 16, ∑ j : Fin 16,
                (tangentialProjectorEntry fkmDefiningFunction x k i * u i) *
                  fkmDefiningFunction.hess x k l *
                  (tangentialProjectorEntry fkmDefiningFunction x l j * u j) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
          _ = ∑ k : Fin 16, ∑ l : Fin 16, ∑ i : Fin 16, ∑ j : Fin 16,
                (tangentialProjectorEntry fkmDefiningFunction x k i * u i) *
                  fkmDefiningFunction.hess x k l *
                  (tangentialProjectorEntry fkmDefiningFunction x l j * u j) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ k : Fin 16, ∑ l : Fin 16, w k * fkmDefiningFunction.hess x k l * w l := by
              refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
              dsimp [w]; rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
        -- done
      exact h4
    have hhess_w :
        (∑ k : Fin 16, ∑ l : Fin 16, w k * fkmDefiningFunction.hess x k l * w l) =
          (32 / 7 : ℝ) * vecNormSq w - 8 * (∑ i : Fin 16, w i * fkmRVec x w i) -
            16 * (∑ a : Fin 5, (s a) ^ 2) := by
      have hp : ∀ k l : Fin 16,
          w k * fkmDefiningFunction.hess x k l * w l =
            ((32 / 7 : ℝ) * (w k * (if k = l then 1 else 0) * w l) +
              (64 / 7 : ℝ) * ((x k * w k) * (x l * w l))) -
              (8 * (w k * (fkmRMat x k l * w l)) +
              16 * (∑ a : Fin 5, (fkmVec a x k * w k) * (fkmVec a x l * w l))) := by
        intro k l; rw [fkmDefiningFunction_hess, hx1]
        have hR : w k * (8 * ∑ a : Fin 5, fkmQuad a x * fkmMat a k l) * w l =
            8 * (w k * (fkmRMat x k l * w l)) := by unfold fkmRMat; ring
        have hM_gen : ∀ α β : ℝ,
            α * (16 * ∑ a : Fin 5, fkmVec a x k * fkmVec a x l) * β =
              16 * ∑ a : Fin 5, (fkmVec a x k * α) * (fkmVec a x l * β) := fun α β => by
          calc α * (16 * ∑ a : Fin 5, fkmVec a x k * fkmVec a x l) * β
              = 16 * (α * (∑ a : Fin 5, fkmVec a x k * fkmVec a x l) * β) := by ring
            _ = 16 * ∑ a : Fin 5, (fkmVec a x k * α) * (fkmVec a x l * β) := by
                congr 1; rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl (fun _ _ => by ring)
        have hM := hM_gen (w k) (w l)
        linarith [hR, hM]
      simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hd1 : (∑ k : Fin 16, ∑ l : Fin 16, (32 / 7 : ℝ) * (w k * (if k = l then (1 : ℝ) else 0) * w l)) =
          (32 / 7 : ℝ) * vecNormSq w := by
        simp_rw [← Finset.mul_sum]; congr 1
        unfold vecNormSq; refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hoff : ∑ l ∈ Finset.univ.erase k, w k * (if k = l then (1 : ℝ) else 0) * w l = 0 :=
          Finset.sum_eq_zero (fun l hl => by simp [(Finset.ne_of_mem_erase hl).symm])
        rw [hoff, add_zero]; simp; ring
      have hd2 : (∑ k : Fin 16, ∑ l : Fin 16, (64 / 7 : ℝ) * ((x k * w k) * (x l * w l))) = 0 := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hwx]; ring
      have hd3 : (∑ k : Fin 16, ∑ l : Fin 16, 8 * (w k * (fkmRMat x k l * w l))) =
          8 * ∑ i : Fin 16, w i * fkmRVec x w i := by
        simp_rw [← Finset.mul_sum]; rfl
      have hd4 : (∑ k : Fin 16, ∑ l : Fin 16, 16 * ∑ a : Fin 5, (fkmVec a x k * w k) * (fkmVec a x l * w l)) =
          16 * ∑ a : Fin 5, (s a) ^ 2 := by
        simp_rw [← Finset.mul_sum]; congr 1
        have hs1 :
            (∑ k : Fin 16, ∑ l : Fin 16, ∑ a : Fin 5, (fkmVec a x k * w k) * (fkmVec a x l * w l)) =
              ∑ a : Fin 5, ∑ k : Fin 16, ∑ l : Fin 16, (fkmVec a x k * w k) * (fkmVec a x l * w l) := by
          calc (∑ k : Fin 16, ∑ l : Fin 16, ∑ a : Fin 5, (fkmVec a x k * w k) * (fkmVec a x l * w l))
              = ∑ k : Fin 16, ∑ a : Fin 5, ∑ l : Fin 16, (fkmVec a x k * w k) * (fkmVec a x l * w l) :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ a : Fin 5, ∑ k : Fin 16, ∑ l : Fin 16, (fkmVec a x k * w k) * (fkmVec a x l * w l) :=
                  Finset.sum_comm
        rw [hs1]; refine Finset.sum_congr rfl (fun a _ => ?_)
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, sq]
      rw [hd1, hd2, hd3, hd4]; ring
    rw [hAq_raw, hhess_w]
    field_simp [ne_of_gt hs3_pos]; ring
  refine ⟨?_, ?_⟩
  · -- Part 1: Exact SOS lower bound `-(27 / 10) * vecNormSq w ≤ ⟨u, A_x u⟩`:
    have hsos :
        vecNormSq (fun i => Real.sqrt 7 * fkmRVec x w i + 2 * w i) =
          8 * vecNormSq w + 4 * Real.sqrt 7 * (∑ i : Fin 16, w i * fkmRVec x w i) := by
      have hexp :
          vecNormSq (fun i => Real.sqrt 7 * fkmRVec x w i + 2 * w i) =
            (Real.sqrt 7) ^ 2 * vecNormSq (fkmRVec x w) +
              4 * Real.sqrt 7 * (∑ i : Fin 16, w i * fkmRVec x w i) + 4 * vecNormSq w := by
        unfold vecNormSq
        have hp : ∀ i : Fin 16,
            (Real.sqrt 7 * fkmRVec x w i + 2 * w i) ^ 2 =
              (Real.sqrt 7) ^ 2 * (fkmRVec x w i) ^ 2 +
                (4 * Real.sqrt 7) * (w i * fkmRVec x w i) + 4 * (w i) ^ 2 := fun _ => by ring
        simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, Real.sq_sqrt (by norm_num), fkmRVec_normSq, hq]; ring
    have hnn1 : 0 ≤ (Real.sqrt 7 / 8) * vecNormSq (fun i => Real.sqrt 7 * fkmRVec x w i + 2 * w i) :=
      mul_nonneg (by positivity) (vecNormSq_nonneg _)
    rw [hsos] at hnn1
    have hs7_sq : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h72 : 0 ≤ Real.sqrt 7 * vecNormSq w + (7 / 2 : ℝ) * (∑ i : Fin 16, w i * fkmRVec x w i) := by
      have h1 : (Real.sqrt 7 / 8) *
          (8 * vecNormSq w + 4 * Real.sqrt 7 * (∑ i : Fin 16, w i * fkmRVec x w i)) =
          Real.sqrt 7 * vecNormSq w + ((Real.sqrt 7) ^ 2 / 2) * (∑ i : Fin 16, w i * fkmRVec x w i) := by
        ring
      rw [h1, hs7_sq] at hnn1
      linarith
    have hnn_s : 0 ≤ 7 * ∑ a : Fin 5, (s a) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hlo_sharp : -(2 + Real.sqrt 7) * vecNormSq w ≤
        Real.sqrt 3 * (∑ i : Fin 16, ∑ j : Fin 16,
          u i * shapeOperatorEntry (m := 14) fkmDefiningFunction x i j * u j) := by
      linarith [hs3_Aq, h72, hnn_s]
    have hcoef_le : -(27 / 10 : ℝ) * Real.sqrt 3 ≤ -(2 + Real.sqrt 7) := by
      linarith [hs3_lo, hs7_hi]
    have hmul_w := mul_le_mul_of_nonneg_right hcoef_le (vecNormSq_nonneg w)
    have hcomb : (-(27 / 10 : ℝ) * vecNormSq w) * Real.sqrt 3 ≤
        (∑ i : Fin 16, ∑ j : Fin 16,
          u i * shapeOperatorEntry (m := 14) fkmDefiningFunction x i j * u j) * Real.sqrt 3 := by
      linarith [hmul_w, hlo_sharp]
    exact le_of_mul_le_mul_right hcomb hs3_pos
  · -- Part 2: Orthogonal split `w = w1 + w0` (`w1 = ∑ a, s_a P_a x`) for upper bound `≤ (23/10) * vecNormSq w`:
    let w1 : Fin 16 → ℝ := fun i => ∑ a : Fin 5, s a * fkmVec a x i
    let w0 : Fin 16 → ℝ := fun i => w i - w1 i
    have hw1_norm : vecNormSq w1 = ∑ a : Fin 5, (s a) ^ 2 := by
      unfold vecNormSq; dsimp [w1]
      have hexp : ∀ i : Fin 16,
          (∑ a : Fin 5, s a * fkmVec a x i) ^ 2 =
            ∑ a : Fin 5, ∑ b : Fin 5, s a * s b * (fkmVec a x i * fkmVec b x i) := by
        intro i; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      simp_rw [hexp]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      have hb : ∀ b : Fin 5,
          (∑ i : Fin 16, s a * s b * (fkmVec a x i * fkmVec b x i)) =
            s a * s b * (if a = b then 1 else 0) := fun b => by
        rw [← Finset.mul_sum, fkmVec_inner a b x, hx1]
      simp_rw [hb]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ b ∈ Finset.univ.erase a, s a * s b * (if a = b then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun b hb2 => by simp [(Finset.ne_of_mem_erase hb2).symm])
      rw [hoff, add_zero]; simp; ring
    have hww1 : (∑ i : Fin 16, w i * w1 i) = vecNormSq w1 := by
      rw [hw1_norm]; dsimp [w1]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hp : ∀ i : Fin 16, w i * (s a * fkmVec a x i) = s a * (fkmVec a x i * w i) :=
        fun _ => by ring
      simp_rw [hp, ← Finset.mul_sum]; dsimp [s]; ring
    have hw0w1 : (∑ i : Fin 16, w0 i * w1 i) = 0 := by
      dsimp [w0]; simp_rw [sub_mul, Finset.sum_sub_distrib]; rw [hww1]; unfold vecNormSq; simp [sq]
    have hw_split_norm : vecNormSq w = vecNormSq w1 + vecNormSq w0 := by
      have hp : ∀ i : Fin 16, (w i) ^ 2 = (w1 i) ^ 2 + (w0 i) ^ 2 + 2 * (w0 i * w1 i) :=
        fun i => by dsimp [w0]; ring
      unfold vecNormSq; simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum, hw0w1]; ring
    have hw1Rw1 : (∑ i : Fin 16, w1 i * fkmRVec x w1 i) = -(4 / 7 : ℝ) * vecNormSq w1 := by
      have hRw1 : ∀ i : Fin 16,
          fkmRVec x w1 i = -(∑ b : Fin 5, s b * fkmVec b (fkmRVec x x) i) := by
        intro i
        have hsum_b : ∀ b : Fin 5,
            fkmRVec x (fkmVec b x) i + fkmVec b (fkmRVec x x) i = 2 * fkmQuad b x * x i := by
          intro b
          unfold fkmVec
          simp_rw [fkmRVec_eq_sum]
          unfold fkmVec
          have h1 :
              (∑ a : Fin 5, fkmQuad a x * ∑ j : Fin 16, fkmMat a i j * ∑ k : Fin 16, fkmMat b j k * x k) +
                (∑ j : Fin 16, fkmMat b i j * ∑ a : Fin 5, fkmQuad a x * ∑ k : Fin 16, fkmMat a j k * x k) =
              ∑ a : Fin 5, fkmQuad a x *
                (∑ k : Fin 16, (∑ j : Fin 16, (fkmMat a i j * fkmMat b j k + fkmMat b i j * fkmMat a j k)) * x k) := by
            have hL1 : ∀ a : Fin 5,
                (∑ j : Fin 16, fkmMat a i j * ∑ k : Fin 16, fkmMat b j k * x k) =
                  ∑ k : Fin 16, (∑ j : Fin 16, fkmMat a i j * fkmMat b j k) * x k := fun a => by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring))
            have hL2 :
                (∑ j : Fin 16, fkmMat b i j * ∑ a : Fin 5, fkmQuad a x * ∑ k : Fin 16, fkmMat a j k * x k) =
                  ∑ a : Fin 5, fkmQuad a x * ∑ k : Fin 16, (∑ j : Fin 16, fkmMat b i j * fkmMat a j k) * x k := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              have hpull : ∀ j : Fin 16,
                  (∑ k : Fin 16, fkmMat b i j * (fkmQuad a x * (fkmMat a j k * x k))) =
                    fkmQuad a x * ∑ k : Fin 16, (fkmMat b i j * fkmMat a j k) * x k := fun j => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
              simp_rw [hpull, ← Finset.mul_sum]; congr 1
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun _ _ => by rw [← Finset.sum_mul])
            simp_rw [hL1]; rw [hL2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_add_distrib]; ring)
          rw [h1]; simp_rw [fkmMat_clifford]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
          have hoff : ∑ a ∈ Finset.univ.erase b,
              fkmQuad a x * (∑ k : Fin 16, (if a = b then (if i = k then (2 : ℝ) else 0) else 0) * x k) = 0 :=
            Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
          rw [hoff, add_zero]; simp only [↓reduceIte]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hoff2 : ∑ k ∈ Finset.univ.erase i, (if i = k then (2 : ℝ) else 0) * x k = 0 :=
            Finset.sum_eq_zero (fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm])
          rw [hoff2, add_zero]; simp; ring
        have hlin_R : fkmRVec x w1 i = ∑ b : Fin 5, s b * fkmRVec x (fkmVec b x) i := by
          unfold fkmRVec; dsimp [w1]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun _ _ => by ring))
        rw [hlin_R]
        have hsum_all :
            (∑ b : Fin 5, s b * fkmRVec x (fkmVec b x) i) +
              (∑ b : Fin 5, s b * fkmVec b (fkmRVec x x) i) =
            ∑ b : Fin 5, s b * (2 * fkmQuad b x * x i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun b _ => by rw [← mul_add, hsum_b b])
        have hrhs0 : (∑ b : Fin 5, s b * (2 * fkmQuad b x * x i)) = 0 := by
          have hp : ∀ b : Fin 5, s b * (2 * fkmQuad b x * x i) = (2 * x i) * (fkmQuad b x * s b) :=
            fun _ => by ring
          simp_rw [hp, ← Finset.mul_sum, hqs_zero, mul_zero]
        linarith
      simp_rw [hRw1]; dsimp [w1]
      have hsym_bc : ∀ y z : Fin 16 → ℝ, ∀ b c : Fin 5,
          (∑ i : Fin 16, fkmVec c y i * fkmVec b z i) + (∑ i : Fin 16, fkmVec b y i * fkmVec c z i) =
            if b = c then 2 * (∑ j : Fin 16, y j * z j) else 0 := by
        intro y z b c
        have hexp : ∀ d e : Fin 5,
            (∑ i : Fin 16, fkmVec d y i * fkmVec e z i) =
              ∑ j : Fin 16, ∑ k : Fin 16, y j * (∑ i : Fin 16, fkmMat d j i * fkmMat e i k) * z k := by
          intro d e; unfold fkmVec
          have hi : ∀ i : Fin 16,
              (∑ j : Fin 16, fkmMat d i j * y j) * (∑ k : Fin 16, fkmMat e i k * z k) =
                ∑ j : Fin 16, ∑ k : Fin 16, (fkmMat d i j * y j) * (fkmMat e i k * z k) := fun i => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
          simp_rw [hi]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [fkmMat_symm d i j]; ring
        rw [hexp c b, hexp b c, ← Finset.sum_add_distrib]
        have hcomb :
            (∑ j : Fin 16, (∑ k : Fin 16, y j * (∑ i : Fin 16, fkmMat c j i * fkmMat b i k) * z k +
              ∑ k : Fin 16, y j * (∑ i : Fin 16, fkmMat b j i * fkmMat c i k) * z k)) =
            ∑ j : Fin 16, ∑ k : Fin 16,
              y j * (∑ i : Fin 16, (fkmMat b j i * fkmMat c i k + fkmMat c j i * fkmMat b i k)) * z k := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_add_distrib]; ring
        rw [hcomb]; simp_rw [fkmMat_clifford b c]
        by_cases hbc : b = c
        · subst hbc; simp only [↓reduceIte]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hoff : ∑ k ∈ Finset.univ.erase j, y j * (if j = k then (2 : ℝ) else 0) * z k = 0 :=
            Finset.sum_eq_zero (fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm])
          rw [hoff, add_zero]; simp; ring
        · simp [hbc]
      have hdouble :
          2 * (∑ i : Fin 16, (∑ c : Fin 5, s c * fkmVec c x i) *
              (-(∑ b : Fin 5, s b * fkmVec b (fkmRVec x x) i))) =
            -(∑ b : Fin 5, ∑ c : Fin 5, s b * s c *
              ((∑ i : Fin 16, fkmVec c x i * fkmVec b (fkmRVec x x) i) +
                (∑ i : Fin 16, fkmVec b x i * fkmVec c (fkmRVec x x) i))) := by
        have hsingle :
            (∑ i : Fin 16, (∑ c : Fin 5, s c * fkmVec c x i) *
                (-(∑ b : Fin 5, s b * fkmVec b (fkmRVec x x) i))) =
              -(∑ b : Fin 5, ∑ c : Fin 5, s b * s c *
                (∑ i : Fin 16, fkmVec c x i * fkmVec b (fkmRVec x x) i)) := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]; congr 1
          have hi : ∀ i : Fin 16,
              (∑ c : Fin 5, s c * fkmVec c x i) * (∑ b : Fin 5, s b * fkmVec b (fkmRVec x x) i) =
                ∑ b : Fin 5, ∑ c : Fin 5, s b * s c * (fkmVec c x i * fkmVec b (fkmRVec x x) i) := by
            intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
          simp_rw [hi]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_); rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
        have hswap_bc :
            (∑ b : Fin 5, ∑ c : Fin 5, s b * s c *
                (∑ i : Fin 16, fkmVec c x i * fkmVec b (fkmRVec x x) i)) =
              ∑ b : Fin 5, ∑ c : Fin 5, s b * s c *
                (∑ i : Fin 16, fkmVec b x i * fkmVec c (fkmRVec x x) i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
        rw [hsingle]
        have h2 :
            -(∑ b : Fin 5, ∑ c : Fin 5, s b * s c *
                ((∑ i : Fin 16, fkmVec c x i * fkmVec b (fkmRVec x x) i) +
                  (∑ i : Fin 16, fkmVec b x i * fkmVec c (fkmRVec x x) i))) =
              -((∑ b : Fin 5, ∑ c : Fin 5, s b * s c *
                  (∑ i : Fin 16, fkmVec c x i * fkmVec b (fkmRVec x x) i)) +
                (∑ b : Fin 5, ∑ c : Fin 5, s b * s c *
                  (∑ i : Fin 16, fkmVec b x i * fkmVec c (fkmRVec x x) i))) := by
          congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h2]; linarith [hswap_bc]
      simp_rw [hsym_bc x (fkmRVec x x)] at hdouble
      have hxRx : (∑ j : Fin 16, x j * fkmRVec x x j) = (4 / 7 : ℝ) := by
        have hp : ∀ j : Fin 16, x j * fkmRVec x x j = ∑ a : Fin 5, fkmQuad a x * (x j * fkmVec a x j) := by
          intro j; rw [fkmRVec_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        simp_rw [hp]; rw [Finset.sum_comm]
        have ha : (∑ a : Fin 5, ∑ j : Fin 16, fkmQuad a x * (x j * fkmVec a x j)) =
            ∑ a : Fin 5, (fkmQuad a x) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => ?_); rw [← Finset.mul_sum]; unfold fkmQuad; ring
        rw [ha, hq]
      have hrhs_eval :
          (∑ b : Fin 5, ∑ c : Fin 5, s b * s c * (if b = c then 2 * (4 / 7 : ℝ) else 0)) =
            (8 / 7 : ℝ) * vecNormSq w1 := by
        rw [hw1_norm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
        have hoff : ∑ c ∈ Finset.univ.erase b, s b * s c * (if b = c then 2 * (4 / 7 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun c hc => by simp [(Finset.ne_of_mem_erase hc).symm])
        rw [hoff, add_zero]; simp; ring
      rw [hxRx, hrhs_eval] at hdouble
      linarith
    have hwR_expand :
        (∑ i : Fin 16, w i * fkmRVec x w i) =
          (∑ i : Fin 16, w1 i * fkmRVec x w1 i) +
            2 * (∑ i : Fin 16, w0 i * fkmRVec x w1 i) +
            (∑ i : Fin 16, w0 i * fkmRVec x w0 i) := by
      have hw_eq : ∀ i : Fin 16, w i = w1 i + w0 i := fun i => by dsimp [w0]; ring
      have hRw_eq : ∀ i : Fin 16, fkmRVec x w i = fkmRVec x w1 i + fkmRVec x w0 i := by
        intro i; unfold fkmRVec; simp_rw [hw_eq, mul_add, Finset.sum_add_distrib]
      have hsym_R : (∑ i : Fin 16, w1 i * fkmRVec x w0 i) = ∑ i : Fin 16, w0 i * fkmRVec x w1 i := by
        unfold fkmRVec; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
        rw [fkmRMat_symm x i j]; ring
      have hp : ∀ i : Fin 16,
          w i * fkmRVec x w i =
            w1 i * fkmRVec x w1 i + w0 i * fkmRVec x w1 i +
              w1 i * fkmRVec x w0 i + w0 i * fkmRVec x w0 i := by
        intro i; rw [hw_eq i, hRw_eq i]; ring
      simp_rw [hp, Finset.sum_add_distrib]; linarith [hsym_R]
    -- Cauchy-Schwarz bounds on `⟨w0, R_x w1⟩` and `⟨w0, R_x w0⟩`:
    have hz1_norm :
        vecNormSq (fun i => fkmRVec x w1 i + (4 / 7 : ℝ) * w1 i) = (12 / 49 : ℝ) * vecNormSq w1 := by
      have hexp :
          vecNormSq (fun i => fkmRVec x w1 i + (4 / 7 : ℝ) * w1 i) =
            vecNormSq (fkmRVec x w1) + (8 / 7 : ℝ) * (∑ i : Fin 16, w1 i * fkmRVec x w1 i) +
              (16 / 49 : ℝ) * vecNormSq w1 := by
        unfold vecNormSq
        have hp : ∀ i : Fin 16,
            (fkmRVec x w1 i + (4 / 7 : ℝ) * w1 i) ^ 2 =
              (fkmRVec x w1 i) ^ 2 + (8 / 7 : ℝ) * (w1 i * fkmRVec x w1 i) +
                (16 / 49 : ℝ) * (w1 i) ^ 2 := fun _ => by ring
        simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, fkmRVec_normSq, hq, hw1Rw1]; ring
    have hcs_cross :
        (7 * (∑ i : Fin 16, w0 i * fkmRVec x w1 i)) ^ 2 ≤ 12 * vecNormSq w1 * vecNormSq w0 := by
      have hshift :
          (∑ i : Fin 16, w0 i * fkmRVec x w1 i) =
            ∑ i : Fin 16, w0 i * (fkmRVec x w1 i + (4 / 7 : ℝ) * w1 i) := by
        have hp : ∀ i : Fin 16,
            w0 i * (fkmRVec x w1 i + (4 / 7 : ℝ) * w1 i) =
              w0 i * fkmRVec x w1 i + (4 / 7 : ℝ) * (w0 i * w1 i) := fun _ => by ring
        simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum, hw0w1]; ring
      have hcs := finset_cauchy_schwarz_sq Finset.univ w0 (fun i => fkmRVec x w1 i + (4 / 7 : ℝ) * w1 i)
      change (∑ i : Fin 16, w0 i * (fkmRVec x w1 i + (4 / 7 : ℝ) * w1 i)) ^ 2 ≤
        vecNormSq w0 * vecNormSq (fun i => fkmRVec x w1 i + (4 / 7 : ℝ) * w1 i) at hcs
      rw [← hshift, hz1_norm] at hcs
      linarith
    have hcs_w0 :
        (7 / 2 : ℝ) * (∑ i : Fin 16, w0 i * fkmRVec x w0 i) ≤ (53 / 20 : ℝ) * vecNormSq w0 := by
      have hcs := finset_cauchy_schwarz_sq Finset.univ w0 (fkmRVec x w0)
      change (∑ i : Fin 16, w0 i * fkmRVec x w0 i) ^ 2 ≤ vecNormSq w0 * vecNormSq (fkmRVec x w0) at hcs
      rw [fkmRVec_normSq, hq] at hcs
      have hsq_le : ((7 / 2 : ℝ) * (∑ i : Fin 16, w0 i * fkmRVec x w0 i)) ^ 2 ≤
          ((53 / 20 : ℝ) * vecNormSq w0) ^ 2 := by
        have h7 : ((7 / 2 : ℝ) * (∑ i : Fin 16, w0 i * fkmRVec x w0 i)) ^ 2 ≤
            7 * (vecNormSq w0) ^ 2 := by linarith [hcs]
        have h7_le : 7 * (vecNormSq w0) ^ 2 ≤ ((53 / 20 : ℝ) * vecNormSq w0) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        linarith
      have hrhs_nn : 0 ≤ (53 / 20 : ℝ) * vecNormSq w0 := mul_nonneg (by norm_num) (vecNormSq_nonneg _)
      have hle_of_sq : ∀ a b : ℝ, a ^ 2 ≤ b ^ 2 → 0 ≤ b → a ≤ b := by
        intro a b hab hb; nlinarith [sq_nonneg (b - a)]
      exact hle_of_sq _ _ hsq_le hrhs_nn
    -- Combine into quadratic SOS with rational coefficients A = 979/1000, C = 3329/1000:
    have hT_le_gen : ∀ X Y T : ℝ, 0 ≤ X → 0 ≤ Y → T ^ 2 ≤ 12 * X * Y →
        T ≤ (979 / 1000 : ℝ) * X + (3329 / 1000 : ℝ) * Y := by
      intro X Y T hX hY hT2
      have hsq_diff :
          ((979 / 1000 : ℝ) * X + (3329 / 1000 : ℝ) * Y) ^ 2 - T ^ 2 =
            ((979 / 1000 : ℝ) * X - (3329 / 1000 : ℝ) * Y) ^ 2 +
              (1036364 / 1000000 : ℝ) * (X * Y) + (12 * X * Y - T ^ 2) := by ring
      have hxy_nn : 0 ≤ X * Y := mul_nonneg hX hY
      have hsum_nn : 0 ≤ (979 / 1000 : ℝ) * X + (3329 / 1000 : ℝ) * Y := by linarith
      nlinarith [hsq_diff, sq_nonneg ((979 / 1000 : ℝ) * X - (3329 / 1000 : ℝ) * Y),
        hxy_nn, hT2, hsum_nn]
    have hT_le := hT_le_gen (vecNormSq w1) (vecNormSq w0)
      (7 * (∑ i : Fin 16, w0 i * fkmRVec x w1 i))
      (vecNormSq_nonneg _) (vecNormSq_nonneg _) hcs_cross
    have hs3_Aq_le :
        Real.sqrt 3 * (∑ i : Fin 16, ∑ j : Fin 16,
            u i * shapeOperatorEntry (m := 14) fkmDefiningFunction x i j * u j) ≤
          (23 / 10 : ℝ) * (173 / 100 : ℝ) * (vecNormSq w1 + vecNormSq w0) := by
      rw [hs3_Aq, hw_split_norm, hwR_expand, hw1Rw1, ← hw1_norm]
      linarith [hT_le, hcs_w0]
    have hmul_s3 :
        (23 / 10 : ℝ) * (173 / 100 : ℝ) * vecNormSq w ≤
          (23 / 10 : ℝ) * Real.sqrt 3 * vecNormSq w := by
      have hc : (23 / 10 : ℝ) * (173 / 100 : ℝ) ≤ (23 / 10 : ℝ) * Real.sqrt 3 := by linarith [hs3_lo]
      exact mul_le_mul_of_nonneg_right hc (vecNormSq_nonneg w)
    have hcomb :
        (∑ i : Fin 16, ∑ j : Fin 16,
          u i * shapeOperatorEntry (m := 14) fkmDefiningFunction x i j * u j) * Real.sqrt 3 ≤
        ((23 / 10 : ℝ) * vecNormSq w) * Real.sqrt 3 := by
      rw [← hw_split_norm] at hs3_Aq_le
      linarith [hs3_Aq_le, hmul_s3]
    exact le_of_mul_le_mul_right hcomb hs3_pos

/-- **Open-Neighborhood Choi-Wang-Free Spectral Exclusion Around `fkmMinimalHypersurface14`**:
`intrinsicSpectralExcludes 14 (27 / 10) (23 / 10)` holds unconditionally (with `2 * max((27/10)²,
(23/10)²) = 729 / 50 > 14` and `14 * (27/10) * (23/10) = 4347 / 50 > 14`), so every `C³`-defined
`S : EmbeddedMinimalSphereHypersurface 14` whose principal curvatures lie in `[-27 / 10, 23 / 10]`
(including both `fkmMinimalHypersurface14` and any variable-curvature `C²`-small minimal
perturbation in that curvature band) satisfies `conditional_intrinsic_asymmetric_yau_pinching`. -/
theorem fkm14_regime_intrinsicSpectralExcludes :
    (14 : ℝ) < 2 * max ((27 / 10 : ℝ) ^ 2) ((23 / 10 : ℝ) ^ 2) ∧
    (14 : ℝ) < (14 : ℝ) * (27 / 10 : ℝ) * (23 / 10 : ℝ) ∧
    intrinsicSpectralExcludes 14 (27 / 10 : ℝ) (23 / 10 : ℝ) := by
  have hmax : max ((27 / 10 : ℝ) ^ 2) ((23 / 10 : ℝ) ^ 2) = (729 / 100 : ℝ) := by
    rw [max_eq_left (by norm_num)]; norm_num
  have hRW_split :
      asymmetricRWBound 14 (11 / 2 : ℝ) (27 / 10 : ℝ) (23 / 10 : ℝ) <
        ((14 : ℝ) - 2) + (4 * (11 / 2 : ℝ)) / (14 : ℝ) := by
    have hbal := asymmetricRWBound_le_balanced 14 (lam := (11 / 2 : ℝ))
      (km := (27 / 10 : ℝ)) (kp := (23 / 10 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hrhs :
        2 * (27 / 10 : ℝ) * (23 / 10 : ℝ) +
          (1 + ((14 : ℕ) : ℝ) * (27 / 10 : ℝ) * (23 / 10 : ℝ) / (11 / 2 : ℝ)) / 4 *
            ((23 / 10 : ℝ) - (27 / 10 : ℝ)) ^ 2 <
        ((14 : ℝ) - 2) + (4 * (11 / 2 : ℝ)) / (14 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hbal hrhs
  refine ⟨by rw [hmax]; norm_num, by norm_num, ?_, ?_⟩
  · intro lam hlam _hlam_lt
    rcases le_or_gt (11 / 2 : ℝ) lam with hhi | hlo
    · left
      have hanti := asymmetricRWBound_anti_lam 14 (lam₁ := (11 / 2 : ℝ)) (lam₂ := lam)
        (km := (27 / 10 : ℝ)) (kp := (23 / 10 : ℝ)) (by norm_num) hhi (by norm_num) (by norm_num)
      have hmono : ((14 : ℝ) - 2) + (4 * (11 / 2 : ℝ)) / (14 : ℝ) ≤
          ((14 : ℝ) - 2) + (4 * lam) / (14 : ℝ) := by linarith
      linarith [hanti, hRW_split, hmono]
    · right
      refine ⟨0, ?_⟩
      have hm0 :
          max ((27 / 10 : ℝ) ^ 2 + 2 * (0 : ℝ) * (27 / 10 : ℝ))
            ((23 / 10 : ℝ) ^ 2 - 2 * (0 : ℝ) * (23 / 10 : ℝ)) = (729 / 100 : ℝ) := by
        simpa using hmax
      change (((14 : ℝ) - 1) / (14 : ℝ)) * lam ^ 2 + (14 : ℝ) * (27 / 10 : ℝ) * (23 / 10 : ℝ) * (0 : ℝ) ^ 2 <
        (((14 : ℝ) - 1) - max ((27 / 10 : ℝ) ^ 2 + 2 * (0 : ℝ) * (27 / 10 : ℝ))
          ((23 / 10 : ℝ) ^ 2 - 2 * (0 : ℝ) * (23 / 10 : ℝ))) * lam
      rw [hm0]
      have h1 : (13 / 14 : ℝ) * lam < (571 / 100 : ℝ) := by linarith
      have hmul := mul_lt_mul_of_pos_right h1 hlam
      linarith
  · have hanti := asymmetricRWBound_anti_lam 14 (lam₁ := (11 / 2 : ℝ)) (lam₂ := (14 : ℝ))
      (km := (27 / 10 : ℝ)) (kp := (23 / 10 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hm14 : (((14 : ℕ) : ℝ)) = (14 : ℝ) := by norm_num
    rw [hm14]
    linarith [hanti, hRW_split]

/-- Any non-zero `C²` eigenfunction `f` with positive eigenvalue `0 < lam` (`Δ_S f + lam f = 0`)
on `S : EmbeddedMinimalSphereHypersurface m` has mean zero and satisfies `trueFirstEigenvalue S ≤ lam`. -/
theorem trueFirstEigenvalue_le_pos_eigenvalue {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (f : TwiceDiffAmbientFunction (m + 2)) {lam : ℝ} (hlam : 0 < lam)
    (hEigen : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami S.Phi f x + lam * f.val x = 0)
    (hNe : ∃ p : S.carrier, f.val p.1 ≠ 0) :
    trueFirstEigenvalue S ≤ lam := by
  let I := minimalSurfaceRiemannianIntegral S
  have hf_cont : Continuous (fun p : S.carrier => f.val p.1) := cont_carrier_val S f
  -- 1. Mean-zero from Green first identity with constant 1:
  have hgr1 := minimalSurface_green_first_identity S (ambientConstOneFunction (m + 2)) f
  dsimp only at hgr1
  have hg0 : ∀ p : S.carrier,
      (∑ i : Fin (m + 2),
        tangentialGradVec S.Phi (ambientConstOneFunction (m + 2)) p.1 i *
          tangentialGradVec S.Phi f p.1 i) = 0 := by
    intro p; refine Finset.sum_eq_zero (fun i _ => ?_)
    have hz : tangentialGradVec S.Phi (ambientConstOneFunction (m + 2)) p.1 i = 0 := by
      unfold tangentialGradVec ambientConstOneFunction; simp
    rw [hz, zero_mul]
  have hpt1 : ∀ p : S.carrier,
      (ambientConstOneFunction (m + 2)).val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1 =
        (-lam) * f.val p.1 := by
    intro p; have he := hEigen p.1 p.2.1 p.2.2
    change 1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1 = (-lam) * f.val p.1
    linarith
  rw [I.eval_congr _ (cont_const 0) hg0, I.map_zero, zero_add,
    I.eval_congr _ (cont_const_mul (-lam) hf_cont) hpt1,
    I.map_const_mul (-lam) _ hf_cont] at hgr1
  have hmean0 : I.eval (fun p : S.carrier => f.val p.1)
      (continuous_on_carrier_of_regularOpenSet S f.continuous_val.continuousOn) = 0 := by
    have h0 : I.eval (fun p : S.carrier => f.val p.1) hf_cont = 0 :=
      (mul_eq_zero.mp hgr1).resolve_left (by linarith)
    exact (I.eval_congr _ hf_cont (fun _ => rfl)).trans h0
  -- 2. Energy identity from Green first identity with f:
  have hgr2 := minimalSurface_green_first_identity S f f
  dsimp only at hgr2
  have hg_cont : ∀ i : Fin (m + 2),
      Continuous (fun p : S.carrier => tangentialGradVec S.Phi f p.1 i) :=
    fun i => continuous_on_carrier_of_regularOpenSet S (tangentialGradVec_hasContPartialsOn S.Phi f i).1
  have hg_norm_c : Continuous (fun p : S.carrier => vecNormSq (tangentialGradVec S.Phi f p.1)) :=
    continuous_vecNormSq_of_coord hg_cont
  have hp_g : ∀ p : S.carrier,
      (∑ i : Fin (m + 2), tangentialGradVec S.Phi f p.1 i * tangentialGradVec S.Phi f p.1 i) =
        vecNormSq (tangentialGradVec S.Phi f p.1) := by
    intro p; unfold vecNormSq; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hp_f : ∀ p : S.carrier,
      f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1 = (-lam) * (f.val p.1) ^ 2 := by
    intro p; have he := hEigen p.1 p.2.1 p.2.2
    have hL : minimalSurfaceLaplaceBeltrami S.Phi f p.1 = -lam * f.val p.1 := by linarith [he]
    rw [hL]; ring
  rw [I.eval_congr _ hg_norm_c hp_g,
    I.eval_congr _ (cont_const_mul (-lam) (cont_sq hf_cont)) hp_f,
    I.map_const_mul (-lam) _ (cont_sq hf_cont)] at hgr2
  have hrr := trueFirstEigenvalue_rayleigh_ritz S f.val f.grad
    f.continuous_val.continuousOn
    (twiceDiff_val_hasContPartialsOn f (regularOpenSet S.Phi))
    hmean0
  have hrr' :
      trueFirstEigenvalue S * I.eval (fun p : S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) ≤
        I.eval (fun p : S.carrier => vecNormSq (tangentialGradVec S.Phi f p.1)) hg_norm_c := by
    have hL : I.eval (fun p : S.carrier => (f.val p.1) ^ 2)
        (cont_sq (continuous_on_carrier_of_regularOpenSet S f.continuous_val.continuousOn)) =
        I.eval (fun p : S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) :=
      I.eval_congr _ _ (fun _ => rfl)
    have hR : I.eval
        (fun p : S.carrier => vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi p.1 i j * f.grad p.1 j))
        (continuous_tangentialGradNormSq_on_carrier S
          (twiceDiff_val_hasContPartialsOn f (regularOpenSet S.Phi))) =
        I.eval (fun p : S.carrier => vecNormSq (tangentialGradVec S.Phi f p.1)) hg_norm_c :=
      I.eval_congr _ _ (fun _ => rfl)
    linarith [hrr, hL, hR]
  have hL2_pos : 0 < I.eval (fun p : S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) :=
    minimalSurface_sq_integral_pos_of_exists_ne_zero S hf_cont hNe
  have hmul_le :
      trueFirstEigenvalue S * I.eval (fun p : S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) ≤
        lam * I.eval (fun p : S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) := by
    linarith [hrr', hgr2]
  exact le_of_mul_le_mul_right hmul_le hL2_pos

/-- **Attainment-Free Higher-Eigenvalue Advance on `fkmMinimalHypersurface14` Over Ruihan Chen
(`arXiv:2611.26893v2`, Section 7, Proposition 7.1, Part 1)**:
Under `trueFirstEigenvalue fkmMinimalHypersurface14 = 14` (requiring **zero** first-eigenfunction
attainment hypothesis), every non-zero `C³` eigenfunction `f3` on `fkmMinimalHypersurface14` with
positive eigenvalue `0 < lam` (`Δ_M f3 + lam f3 = 0`) and orthogonal to coordinate functions `V_X`
under `minimalSurfaceRiemannianIntegral fkmMinimalHypersurface14` satisfies `(173 / 10 : ℝ) ≤ lam`
(`17.3`), strictly exceeding Ruihan Chen Prop. 7.1 Eq. `(7.1)`'s bound
`2 * (14 + 1 - ⟨u₀, A_{x₀} u₀⟩²) = (46 - 16 √7) / 3 < 15.62 < 17.3`. -/
theorem fkm14_higher_eigenvalue_improves_chen
    (hYau : trueFirstEigenvalue fkmMinimalHypersurface14 = (14 : ℝ))
    (f3 : ThriceDiffAmbientFunction 16) {lam : ℝ} (hlam : 0 < lam)
    (hEigen : ∀ x : Fin 16 → ℝ, vecNormSq x = 1 → fkmMinimalHypersurface14.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami fkmMinimalHypersurface14.Phi f3.toTwiceDiffAmbientFunction x +
        lam * f3.toTwiceDiffAmbientFunction.val x = 0)
    (hNe : ∃ p : fkmMinimalHypersurface14.carrier, f3.toTwiceDiffAmbientFunction.val p.1 ≠ 0)
    (hOrthX : ∀ i : Fin 16,
      (minimalSurfaceRiemannianIntegral fkmMinimalHypersurface14).eval
        (fun p : fkmMinimalHypersurface14.carrier => f3.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
        (cont_mul (cont_carrier_val fkmMinimalHypersurface14 f3.toTwiceDiffAmbientFunction)
          (cont_carrier_coord fkmMinimalHypersurface14 i)) = 0) :
    (173 / 10 : ℝ) ≤ lam ∧
    2 * ((14 : ℝ) + 1 - (-(2 + Real.sqrt 7) / Real.sqrt 3) ^ 2) < (173 / 10 : ℝ) := by
  have hge14 : (14 : ℝ) ≤ lam := by
    have h := trueFirstEigenvalue_le_pos_eigenvalue fkmMinimalHypersurface14
      f3.toTwiceDiffAmbientFunction hlam hEigen hNe
    linarith [h, hYau]
  have hmaster := (asymmetric_higher_eigenvalue_under_yau
    fkmMinimalHypersurface14 fkmDefiningFunction3 f3 rfl
    (by simpa using hYau) hlam (km := (27 / 10 : ℝ)) (kp := (23 / 10 : ℝ))
    (by norm_num) (by norm_num) hEigen hNe hOrthX
    (fun x hx1 hx0 u => (fkm14_asymmetric_principal_curvature_bounds hx1 hx0 u).1)
    (fun x hx1 hx0 u => (fkm14_asymmetric_principal_curvature_bounds hx1 hx0 u).2)).1
  have hm14 : ((14 : ℕ) : ℝ) = (14 : ℝ) := by norm_num
  rw [hm14] at hmaster
  -- Step 1 bootstrap: `14 ≤ lam ⟹ 17 ≤ lam`:
  have hge17 : (17 : ℝ) ≤ lam := by
    have hanti1 := asymmetricRWBound_anti_lam 14 (lam₁ := (14 : ℝ)) (lam₂ := lam)
      (km := (27 / 10 : ℝ)) (kp := (23 / 10 : ℝ)) (by norm_num) hge14 (by norm_num) (by norm_num)
    have hbal1 := asymmetricRWBound_le_balanced 14 (lam := (14 : ℝ))
      (km := (27 / 10 : ℝ)) (kp := (23 / 10 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hrhs1 :
        2 * (27 / 10 : ℝ) * (23 / 10 : ℝ) +
          (1 + ((14 : ℕ) : ℝ) * (27 / 10 : ℝ) * (23 / 10 : ℝ) / (14 : ℝ)) / 4 *
            ((23 / 10 : ℝ) - (27 / 10 : ℝ)) ^ 2 ≤ (13 : ℝ) := by
      norm_num
    linarith [hmaster, hanti1, hbal1, hrhs1]
  -- Step 2 bootstrap: `17 ≤ lam ⟹ 173 / 10 ≤ lam`:
  have hge173 : (173 / 10 : ℝ) ≤ lam := by
    have hanti2 := asymmetricRWBound_anti_lam 14 (lam₁ := (17 : ℝ)) (lam₂ := lam)
      (km := (27 / 10 : ℝ)) (kp := (23 / 10 : ℝ)) (by norm_num) hge17 (by norm_num) (by norm_num)
    have hbal2 := asymmetricRWBound_le_balanced 14 (lam := (17 : ℝ))
      (km := (27 / 10 : ℝ)) (kp := (23 / 10 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hrhs2 :
        2 * (27 / 10 : ℝ) * (23 / 10 : ℝ) +
          (1 + ((14 : ℕ) : ℝ) * (27 / 10 : ℝ) * (23 / 10 : ℝ) / (17 : ℝ)) / 4 *
            ((23 / 10 : ℝ) - (27 / 10 : ℝ)) ^ 2 ≤ (127 / 10 : ℝ) := by
      norm_num
    linarith [hmaster, hanti2, hbal2, hrhs2]
  -- Strict improvement over Chen Prop. 7.1's `2 * (15 - (-(2 + √7)/√3)²)`:
  have hchen_lt : 2 * ((14 : ℝ) + 1 - (-(2 + Real.sqrt 7) / Real.sqrt 3) ^ 2) < (173 / 10 : ℝ) := by
    have hsq : (-(2 + Real.sqrt 7) / Real.sqrt 3) ^ 2 = (11 + 4 * Real.sqrt 7) / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      have hs7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      have hn : (-(2 + Real.sqrt 7)) ^ 2 = 11 + 4 * Real.sqrt 7 := by nlinarith [hs7]
      rw [hn]
    rw [hsq]
    have hs7_lo : (26 / 10 : ℝ) < Real.sqrt 7 := by
      have h1 : (26 / 10 : ℝ) ^ 2 < (Real.sqrt 7) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 7]
    linarith
  exact ⟨hge173, hchen_lt⟩

end TruthMines.YauMinimalHypersurfaceEigenvalue
