import TruthMines.Frontier
import TruthMines.AdelicCasoratianAndUniformAbc.CasoratianMultiCenterFiltration
import TruthMines.AdelicCasoratianAndUniformAbc.GeneralizedWronskianSubspaceFiltration
import TruthMines.AdelicCasoratianAndUniformAbc.MultiCenterOrbitAbcAndRothSubspaceBridges
import TruthMines.AdelicCasoratianAndUniformAbc.ThreeCuspCasoratianClosureAndBelyiBarrier

/-!
# Named Questions and Frontier for Adelic Casoratian Filtrations and 3-Cusp Sub-Threshold `abc` Closure

Registers the formally verified multi-center Casoratian, 3-cusp sub-threshold `abc` closure, and
Belyi / saddle-point barrier results in `TruthMines.AdelicCasoratianAndUniformAbc`:

## Settled Structural Results & Quantitative Advances

1. **`MultiCenterCasoratianNonvanishingAndAdelicContraction`**:
   Replaces full Hasse–Schmidt Taylor cones on `gridS` with a `(k + 1)`-layer shifted Casoratian
   matrix `casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ` on `casoratianGrid k m q v_vec`. Proves
   unconditional full row rank (`exists_nonsingular_casoratian_multicenter_minor`) via iterated
   twisted difference annihilation of exponential-polynomial eigenfunctions together with
   place-dependent multi-center adelic determinant contraction
   (`casoratian_placeDependent_adelic_determinant_bound`).
2. **`ThreeCuspCasoratianSubThresholdScaleAndSubexponentialAbc`**:
   Eliminates all auxiliary `casoratianPsi`, `ϖ`, `ρ_star`, and `ρ` variables by closing the
   3-cusp `S₃`-orbit shifted Casoratian engine (`k = 3`) at the sub-threshold dyadic prime scale
   `casoratian3CuspScaleC1 K = (3 / 4) * [K : ℚ] < [K : ℚ]` (`16 * casoratian3CuspScaleC1 K = 3 * abcScaleC1 K`),
   proving `4 * casoratian3CuspMainExpC K < abcMainExpC K` (independently of `shellArchFactor K`)
   together with both the explicit `Height.logHeight₁ x ≤ exp (casoratian3CuspMainExpC K * Ψ(W))`
   and `ε`-subexponential `Real.posLog (absoluteLogHeight x)` bounds across every number field `K`.
3. **`ThreeCuspBelyiRigidityAndConeAvoidingCasoratianSaddleBarrier`**:
   Proves `{0, 1, ∞}` Belyi–Mason–Stothers cusp rigidity over any characteristic-zero
   algebraically closed field `L` (`rational_map_3cusp_preimage_card_ge_deg_add_2`), and isolates
   the exact cone-avoiding shifted Casoratian saddle-point obstruction
   (`cone_avoiding_casoratian_saddle_point_barrier`), proving that any shifted Casoratian
   balance against a single `(m + 1) * 2 ^ m + k` base block forces `G_net ≫ W / log W`.

## Open Frontier Question

* **`UniformDegreeNormalizedNumberFieldAbcConjecture`**:
  Vojta's uniform degree-normalized `abc` conjecture across all algebraic number fields `K` with a
  field-independent constant `C(ε) > 0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 50000

namespace TruthMines.AdelicCasoratianAndUniformAbc

open Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.MultiCenterPadeDeterminantBarriers
open scoped Classical Finset BigOperators NumberField Matrix

/-! ## Settled questions -/

/-- **Multi-Center Shifted Casoratian Non-Vanishing and Place-Dependent Adelic Determinant
Contraction**:
Over any characteristic-zero field `K` (`2 ≤ m`, `q.Prime`), the `(k + 1)`-layer shifted
Casoratian matrix `casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ` has full row rank for injective
centers `z : Fin k → K` (`z j ∉ {0, 1}`), and over any algebraic number field `K` (`k ≥ 1`) its
non-singular minor contracts the sum of pairwise-disjoint finite and archimedean proximity gains
across all `k` centers against `∑ j, Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j)) / paramD m q`
while sharing a single `AIndex m q` polynomial base block of weight `(m + 1) * 2 ^ m`. -/
@[open_question, search_keys "Casoratian determinant" "multicenter Pade" "adelic filtration" "abc inequality" "Pasten"]
def MultiCenterCasoratianNonvanishingAndAdelicContraction : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (k m q : ℕ),
    2 ≤ m → q.Prime →
    ∀ (v_vec : Fin m → ℤ),
      (∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ)) →
      (∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i) →
      ∀ (Bset : Fin k → Finset (Fin m → ℕ)),
        (∀ (j : Fin k), ∀ β ∈ Bset j, ∑ i : Fin m, β i < paramD m q) →
        ∀ (z : Fin k → K), Function.Injective z →
          (∀ j : Fin k, z j ≠ 0) → (∀ j : Fin k, z j ≠ 1) →
          ∀ (ϖ : Fin k → Fin m → K), (∀ j i, ϖ j i ≠ 0) →
          ∀ (ρ_star : Fin k → K), (∀ j, ρ_star j ≠ 0) →
          ∀ (ρ : Fin k → Fin m → K), (∀ j i, ρ j i ≠ 0) →
          ∃ colSel : CasoratianRow m q Bset → CasoratianCol k m q v_vec,
            Function.Injective colSel ∧
              ((casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).submatrix id colSel).det ≠ 0) ∧
  (∀ (K : Type) [Field K] [NumberField K] (k m q : ℕ),
    1 ≤ k → 2 ≤ m → q.Prime →
    ∀ (v_vec : Fin m → ℤ),
      (∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ)) →
      (∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i) →
      ∀ (z : Fin k → K), Function.Injective z →
        (∀ j : Fin k, z j ≠ 0) → (∀ j : Fin k, z j ≠ 1) →
        ∀ (ϖ : Fin k → Fin m → K), (∀ j i, ϖ j i ≠ 0) →
        ∀ (ρ_star : Fin k → K), (∀ j, ρ_star j ≠ 0) →
        ∀ (ρ : Fin k → Fin m → K), (∀ j i, ρ j i ≠ 0) →
        (∀ (v : NumberField.FinitePlace K) (j : Fin k), v (ρ_star j) ≤ 1) →
        (∀ (v : NumberField.FinitePlace K) (j : Fin k) (i : Fin m), v (ρ j i) ≤ 1) →
        ∀ (T_fin : Fin k → Finset (NumberField.FinitePlace K)),
          Pairwise (fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂)) →
          ∀ (δ_fin : NumberField.FinitePlace K → ℝ),
            (∀ j, ∀ v ∈ T_fin j, 0 < δ_fin v) →
            (∀ j, ∀ v ∈ T_fin j, δ_fin v ≤ 1) →
            (∀ j, ∀ v ∈ T_fin j, v (z j) = 1) →
            (∀ j, ∀ v ∈ T_fin j, ∀ i : Fin m, v (ϖ j i) = 1) →
            (∀ j, ∀ v ∈ T_fin j, v (z j - 1) ≤ (δ_fin v) ^ q) →
            (∀ j, ∀ v ∈ T_fin j, ∀ i : Fin m, v (ρ j i * ϖ j i - ρ_star j) ≤ δ_fin v) →
            ∀ (B_arch : Fin k → ℝ), (∀ j, 1 ≤ B_arch j) →
              (∀ (w : NumberField.InfinitePlace K) (j : Fin k), w (ρ_star j) ≤ B_arch j) →
              (∀ (w : NumberField.InfinitePlace K) (j : Fin k) (i : Fin m), w (ρ j i) ≤ B_arch j) →
              ∀ (g_arch : Fin k → NumberField.InfinitePlace K → ℝ),
                (∀ j w, 0 ≤ g_arch j w) →
                (∀ w j₁ j₂, 0 < g_arch j₁ w → 0 < g_arch j₂ w → j₁ = j₂) →
                (∀ j w, 0 < g_arch j w →
                  1 / 2 ≤ w (z j) ∧
                  w (z j - 1) ≤ Real.exp (-(q : ℝ) * g_arch j w) ∧
                  ∀ i : Fin m, w (ρ j i * ϖ j i / ρ_star j - 1) ≤ Real.exp (-g_arch j w)) →
                let n_K : ℝ := (Module.finrank ℚ K : ℝ)
                let G_center : Fin k → ℝ := fun j =>
                  (∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
                    ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w
                ((∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j)) / 2 ≤
                  (∑ j : Fin k, Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) /
                      (paramD m q : ℝ) +
                    n_K * (∑ j : Fin k, Real.log (B_arch j)) / ((m : ℝ) + 1) +
                    n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m *
                        (9 + 2 * (k : ℝ) / (paramD m q : ℝ)) +
                      (k : ℝ) * (28 + 3 * (k : ℝ) / (paramD m q : ℝ))))

theorem multiCenterCasoratianNonvanishingAndAdelicContraction_proved :
    MultiCenterCasoratianNonvanishingAndAdelicContraction := by
  refine ⟨?_, ?_⟩
  · intro K _ _ k m q hm hq v_vec hv hv_mod Bset hB z hz_inj hz0 hz1 ϖ hϖ ρ_star hρs ρ hρ
    exact exists_nonsingular_casoratian_multicenter_minor hm hq hv hv_mod hB hz_inj hz0 hz1
      hϖ hρs hρ
  · intro K _ _ k m q hk hm hq v_vec hv hv_mod z hz_inj hz0 hz1 ϖ hϖ ρ_star hρs ρ hρ
      hv_int_s hv_int_ρ T_fin hT_disj δ_fin hδ_pos hδ_le hv_uz hv_uϖ hv_pz hv_pf
      B_arch hB1 hw_ρs hw_ρ g_arch hg_nn hg_disj hw_act
    exact casoratian_placeDependent_adelic_determinant_bound hk hm hq hv hv_mod hz_inj hz0 hz1
      hϖ hρs hρ hv_int_s hv_int_ρ T_fin hT_disj δ_fin hδ_pos hδ_le hv_uz hv_uϖ hv_pz hv_pf
      B_arch hB1 hw_ρs hw_ρ g_arch hg_nn hg_disj hw_act

/-- **3-Cusp Shifted Casoratian Sub-Threshold Scale and Improved Sub-Exponential Number-Field `abc`
Bound**:
Over every algebraic number field `K`, executing the 3-cusp `S₃`-orbit shifted Casoratian engine
(`k = 3`) at the sub-threshold dyadic prime scale `casoratian3CuspScaleC1 K = (3 / 4) * [K : ℚ] < [K : ℚ]`
(`16 * casoratian3CuspScaleC1 K = 3 * abcScaleC1 K`) eliminates all auxiliary `casoratianPsi`,
`ϖ`, `ρ_star`, and `ρ` variables and proves `4 * casoratian3CuspMainExpC K < abcMainExpC K`
(strictly 4× smaller main sub-exponential exponent, independent of `shellArchFactor K`), together
with both the explicit `Height.logHeight₁ x` bound and the `ε`-subexponential `Real.posLog (absoluteLogHeight x)`
bound for all `x ∈ K \ {0, 1}`. -/
@[open_question, search_keys "three cusps" "Casoratian determinant" "subexponential abc" "number field abc" "Pasten"]
def ThreeCuspCasoratianSubThresholdScaleAndSubexponentialAbc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (casoratian3CuspScaleC1 K < (Module.finrank ℚ K : ℝ) ∧
      16 * casoratian3CuspScaleC1 K = 3 * abcScaleC1 K ∧
      0 < casoratian3CuspMainExpC K ∧
      4 * casoratian3CuspMainExpC K < abcMainExpC K) ∧
    (∀ x : K, x ≠ 0 → x ≠ 1 →
      let W : ℝ := max (logarithmicRadical x) (casoratian3CuspRadFloor K)
      Height.logHeight₁ x ≤
        Real.exp (casoratian3CuspMainExpC K * (W * Real.log (Real.log W) / Real.log W)) ∧
      Real.posLog (absoluteLogHeight x) ≤
        casoratian3CuspMainExpC K * (W * Real.log (Real.log W) / Real.log W)) ∧
    (∃ C_K : ℝ, 0 < C_K ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W₀ : ℝ := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤
          C_K * (W₀ * Real.log (Real.log W₀) / Real.log W₀))

theorem threeCuspCasoratianSubThresholdScaleAndSubexponentialAbc_proved :
    ThreeCuspCasoratianSubThresholdScaleAndSubexponentialAbc := by
  intro K _ _
  refine ⟨casoratian3CuspMainExpC_lt_abcMainExpC K, ?_, ?_⟩
  · intro x hx0 hx1
    exact ⟨casoratian3Cusp_logHeight₁_le_exp hx0 hx1,
      (casoratian3Cusp_number_field_abc_subexponential K).1 x hx0 hx1⟩
  · exact (casoratian3Cusp_number_field_abc_subexponential K).2

/-- **`{0, 1, ∞}` Belyi–Mason–Stothers Cusp Rigidity and Cone-Avoiding Shifted Casoratian
Saddle-Point Barrier**:
1. Over any characteristic-zero algebraically closed field `L`, every non-constant coprime rational
   map `φ = A / B` (`A ≠ 0`, `B ≠ 0`, `A ≠ B`, `IsCoprime A B`, `1 ≤ max A.natDegree B.natDegree`)
   has at least `max A.natDegree B.natDegree + 2` distinct projective preimages in `φ⁻¹({0, 1, ∞})`.
2. Any shifted Casoratian balance `α * W ≤ t + G_net` and
   `t / (m + 1) + c₀ * ((m + 1) * 2 ^ m + k) ≤ κ * G_net` (`16 ≤ W`, `1 ≤ m`, `1 ≤ k`, `0 < α`,
   `0 < c₀`, `0 < κ`, `0 ≤ t`, `0 ≤ G_net`) forces
   `min (α / (2 * κ + 1)) (c₀ / κ) * (W / Real.log W) ≤ G_net`. -/
@[open_question, search_keys "Belyi map" "Mason-Stothers" "three cusps" "Casoratian" "saddle point barrier" "subexponential abc"]
def ThreeCuspBelyiRigidityAndConeAvoidingCasoratianSaddleBarrier : Prop :=
  (∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
    (A B : L[X]), A ≠ 0 → B ≠ 0 → A ≠ B → IsCoprime A B →
    1 ≤ max A.natDegree B.natDegree →
    max A.natDegree B.natDegree + 2 ≤
      (A.roots.toFinset ∪ B.roots.toFinset ∪ (A - B).roots.toFinset).card +
        rationalMap3CuspInfHit A B) ∧
  (∀ (α c₀ κ W t G_net : ℝ) (m k : ℕ),
    0 < α → 0 < c₀ → 0 < κ → 16 ≤ W → 1 ≤ m → 1 ≤ k → 0 ≤ t → 0 ≤ G_net →
    α * W ≤ t + G_net →
    t / ((m : ℝ) + 1) + c₀ * (((m : ℝ) + 1) * (2 : ℝ) ^ m + (k : ℝ)) ≤ κ * G_net →
    min (α / (2 * κ + 1)) (c₀ / κ) * (W / Real.log W) ≤ G_net)

theorem threeCuspBelyiRigidityAndConeAvoidingCasoratianSaddleBarrier_proved :
    ThreeCuspBelyiRigidityAndConeAvoidingCasoratianSaddleBarrier := by
  refine ⟨?_, ?_⟩
  · intro L _ _ _ A B hA hB hAB hcop hdeg
    exact rational_map_3cusp_preimage_card_ge_deg_add_2 hA hB hAB hcop hdeg
  · intro α c₀ κ W t G_net m k hα hc₀ hκ hW hm hk ht hG hW_tot hbal
    exact cone_avoiding_casoratian_saddle_point_barrier hα hc₀ hκ hW hm hk ht hG hW_tot hbal

/-! ## Open frontier question -/

/-- **Vojta's Uniform Degree-Normalized Number-Field `abc` Conjecture**:
For every `ε > 0`, does there exist a field-independent constant `C > 0` (depending only on `ε`,
independent of both `[K : ℚ]` and `discr K`) such that for every algebraic number field `K` and
every `x ∈ K \ {0, 1}`,
`absoluteLogHeight x ≤ C + (1 + ε) * (logarithmicRadical x + log |discr K| / [K : ℚ])`?
Over `K = ℚ` (`discr ℚ = 1`), this specializes directly to the Masser–Oesterlé `abc` conjecture. -/
@[open_question, search_keys "uniform abc conjecture" "Vojta abc" "number field abc" "logarithmic radical" "discriminant"]
def UniformDegreeNormalizedNumberFieldAbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K] (x : K),
        x ≠ 0 → x ≠ 1 →
        absoluteLogHeight x ≤
          C + (1 + ε) *
            (logarithmicRadical x +
              Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ))

end TruthMines.AdelicCasoratianAndUniformAbc
