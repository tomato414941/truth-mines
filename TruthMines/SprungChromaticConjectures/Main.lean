module

public import TruthMines.SprungChromaticConjectures.EllipticCurveAndHasse
public import TruthMines.SprungChromaticConjectures.SprungLogarithmAndInterpolation
public import TruthMines.SprungChromaticConjectures.ReciprocalQueueAndInterpolant
public import TruthMines.SprungChromaticConjectures.CuspFormNonvanishing
public import TruthMines.SprungChromaticConjectures.BirchFrickeAndEllipticBridge

/-!
# Headline Theorems: Unconditional Reciprocal-Queue Nonvanishing, Sharp Order Bounds,
  Two-Row Mixed-Sign Determinants, Dyadic Hatted Obstruction, and Arithmetic Bridges
  to Sprung Conjectures 6.15 & 7.15, Lei–Sujatha Theorem 1.2, and Adachi Conjecture 2.21

This file collects the top-level exported theorems of `TruthMines/SprungChromaticConjectures/`
(`0 sorry`, `0 native_decide`, standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`):

1. **Unconditional Characteristic-Free Hasse Bound, Nonzero Supersingular Trace Classification,
   and Tame Character Self-Inversion**:
   - `headline_nonzero_supersingular_trace_and_tame_self_inverse`: proves unconditionally that for
     every rational elliptic curve `W : WeierstrassCurve ℚ` with good supersingular reduction at `p`
     and `apTrace W p ≠ 0`, `(p, apTrace W p) ∈ {(2, ±2), (3, ±3)}` and every character
     `η : TameDelta p →* G` is self-inverse (`(η g)⁻¹ = η g` and `η (g⁻¹) = η g`).
2. **Sprung Conjecture 6.15 (Constructive `Γ₀(N)` Modular-Symbol Queue, Rigid-Analytic
   `Log_{α,β}` Interpolation, Simultaneous Nonvanishing, Sharp Order Gap `≤ 1`, and Uniform Cubic
   Linear Independence `≤ r + 3`)**:
   - `headline_sprung_conjecture_6_15_elliptic`: given a classical period-normalized `Γ₀(N)`
     modular-symbol attachment `A : EllipticModularSymbolAttachment W p` (`HasGoodSupersingularReductionAt W p`,
     `apTrace W p ≠ 0`, all tame characters `η`) with a nonzero finite-level cyclotomic projection,
     constructs the Mazur–Tate queue `A.mazurTateQueue η`, proves its Hecke `T_p` queue congruence
     and Birch–Fricke functional equation, constructs the unique integral chromatic `p`-adic `L`-pair
     `(L_p^♯(W, η), L_p^♭(W, η)) ∈ ℤ_[p]⟦X⟧²`, proves its exact rigid-analytic `sprungLogMatrix`
     interpolation formula on `ℂ_[p]`, and proves `L_p^♯ ≠ 0`, `L_p^♭ ≠ 0`,
     `|ord_X(L_p^♯) - ord_X(L_p^♭)| ≤ 1`, and `ℂ_[p]`-linear independence
     `ord_X(c₁ L_p^♯ + c₂ L_p^♭) ≤ r + 3`.
   - `headline_sprung_order_bounds_sharp`: proves unconditionally on reciprocal queues that both the
     order-gap bound `1` (witnessed by `(1, 0)`) and the cubic linear-combination bound `r + 3`
     (witnessed by `(0, 3)`) are sharp for every prime `p` and every nonzero `a ∈ p ℤ_[p]`.
3. **Sprung Conjecture 7.15, Unconditional Removal of the Nonvanishing Hypothesis in
   Lei–Sujatha Theorem 1.2, and Nonzero-Trace Cases of Adachi's 2-adic Conjecture 2.21
   (Including Opposite Split Mixed Signs at `a_2 = ±2`)**:
   - `headline_sprung_conjecture_7_15_and_lei_sujatha`: from `A : EllipticModularSymbolAttachment W p`
     and the Kato–Coleman–Poitou–Tate exact sequences, proves that both signed Pontryagin-dual
     Selmer modules `X_sharp` and `X_flat` are `ℤ_[p]⟦X⟧`-torsion across all
     `(p, a_p) ∈ {(2, ±2), (3, ±3)}` and all tame characters `η`, discharging the `L_p^{♯/♭} ≠ 0`
     assumption of Lei–Sujatha (2021, Theorem 1.2).
   - `headline_two_row_mixed_sign_determinant`: proves unconditionally on reciprocal queues at
     `p ∈ {2, 3}` with `0 ≠ a ∈ p ℤ_[p]` (allowing distinct multipliers `u_W, u_Z`) that
     `W^♯ Z^♭ + W^♭ Z^♯ ≠ 0` with exact vanishing order in `{r + s, r + s + 1}`.
   - `headline_adachi_conjecture_2_21_nonzero_trace_constant_signs` &
     `headline_adachi_conjecture_2_21_split_mixed_signs`: proves `ℤ_[p]⟦X⟧`-torsion of signed
     Selmer duals over unramified real quadratic `F = ℚ(√D)` across all nonzero-trace regimes
     (`a_2 = ±2`, `a_3 = ±3`), covering both constant sign choices (`a_p(W_D) = ±a_p(W)`, split or
     inert) and opposite split mixed sign choices `(♯, ♭)` and `(♭, ♯)` (`a_p(W_D) = a_p(W)`).
4. **Unconditional Pointwise Obstruction to Sprung 2017's Printed `p = 2` Hatted Factorization**:
   - `headline_sprung_2017_dyadic_hatted_obstruction`: proves unconditionally that for every nonzero
     integral dyadic queue with `a = ±2` and `α + β = a`, the printed `p = 2` hatted matrix product
     of Sprung (2017, Def. 4.1 & Thm. 2.14(a)) fails primitive-root interpolation at every level
     above a threshold except at most one, and already at layer `m = 0` when `a = -2`,
     `P 1 0 = 1`, `P 1 1 = -1`.
5. **Unconditional `0-sorry` `WeierstrassCurve ℚ` and Reciprocal-Queue Satisfiability Witnesses**:
   - `headline_elliptic_witnesses_all_five_supersingular_regimes` (`5077a1` and `curve17747`) and
     `headline_nonvacuous_reciprocal_queue_and_mixed_det_witnesses`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open PowerSeries Matrix WeierstrassCurve

namespace TruthMines.SprungChromaticConjectures

/-- **Headline Theorem 1 (Unconditional Supersingular Trace Classification & Tame Character
Self-Inversion)**:
every rational elliptic curve `W : WeierstrassCurve ℚ` with good supersingular reduction at prime
`p` satisfies Hasse's strict bound `(apTrace W p)^2 < 4 p`; whenever `apTrace W p ≠ 0`, we have
`(p, apTrace W p) ∈ {(2, ±2), (3, ±3)}` and every character `η : TameDelta p →* G` is self-inverse. -/
theorem headline_nonzero_supersingular_trace_and_tame_self_inverse
    (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0)
    {G : Type*} [Group G] (η : TameDelta p →* G) :
    (apTrace W p) ^ 2 < 4 * (p : ℤ) ∧
      ((p = 2 ∧ (apTrace W p = 2 ∨ apTrace W p = -2)) ∨
        (p = 3 ∧ (apTrace W p = 3 ∨ apTrace W p = -3))) ∧
      ∀ g : TameDelta p, (η g)⁻¹ = η g ∧ η (g⁻¹) = η g :=
  ⟨apTrace_sq_lt_four_mul_prime W p hss.1,
    nonzero_supersingular_trace_classification W p hss hne,
    fun g ↦ tameCharacter_self_inverse_of_nonzero_supersingular_trace hss hne η g⟩

/-- **Headline Theorem 2 (Sprung Conjecture 6.15 — Constructive `Γ₀(N)` Modular-Symbol Queue,
Rigid-Analytic `Log_{α,β}` Interpolation, Simultaneous Nonvanishing, Order Gap `≤ 1`, and
Uniform Cubic Linear Independence `≤ r + 3`)**:
for every `W : WeierstrassCurve ℚ` with `HasGoodSupersingularReductionAt W p` and `apTrace W p ≠ 0`,
every modular-symbol attachment `A : EllipticModularSymbolAttachment W p`, and every tame character
`η : TameDelta p →* ℤ_[p]ˣ` with a nonzero finite-level cyclotomic projection:
1. `A.signedLPair hss hne η = (L_p^♯, L_p^♭)` is the unique `ℤ_[p]⟦X⟧²` interpolant of
   `A.mazurTateQueue η` and satisfies Sprung's literal rigid-analytic `Log_{α,β}(1 + X)` evaluation
   formula at all primitive `p^{n+1}`-th roots of unity `z ∈ ℂ_[p]`;
2. Both `L_p^♯ ≠ 0` and `L_p^♭ ≠ 0`, with `|ord_X(L_p^♯) - ord_X(L_p^♭)| ≤ 1`;
3. `L_p^♯` and `L_p^♭` are `ℂ_[p]`-linearly independent with `ord_X(c₁ L_p^♯ + c₂ L_p^♭) ≤ r + 3`
   for all `(c₁, c₂) ∈ ℂ_[p]² \ {(0, 0)}`. -/
theorem headline_sprung_conjecture_6_15_elliptic
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p)
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0)
    (η : TameDelta p →* ℤ_[p]ˣ)
    (hnonvan : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A.mazurTateQueue η n) :
    let L := A.signedLPair hss hne η
    (SignedReciprocity.Interpolates p (apTrace W p : ℤ_[p]) (A.mazurTateQueue η) L ∧
      ∀ w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧,
        SignedReciprocity.Interpolates p (apTrace W p : ℤ_[p]) (A.mazurTateQueue η) w → w = L) ∧
    (∀ (α β : ℂ_[p]), α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) →
      ∀ (n : ℕ) (z : ℂ_[p]) (hz : IsPrimitiveRoot z (p ^ (n + 1))),
        let hs := SignedReciprocity.root_small hz.pow_eq_one
        ![SignedReciprocity.value z L.1, SignedReciprocity.value z L.2] ᵥ*
            (sprungLogMatrix ℂ_[p] p (apTrace W p) (Fact.out : p.Prime)
              (padicComplex_norm_p p) hss.2 α β).map (evalDiscHom hs) =
          ![(α⁻¹) ^ (n + 1 + sprungCExp p) *
              SignedReciprocity.value z (A.mazurTateQueue η (n + 1)),
            (β⁻¹) ^ (n + 1 + sprungCExp p) *
              SignedReciprocity.value z (A.mazurTateQueue η (n + 1))]) ∧
    L.1 ≠ 0 ∧ L.2 ≠ 0 ∧
    L.1.order ≤ L.2.order + 1 ∧ L.2.order ≤ L.1.order + 1 ∧
    ∃ r : ℕ, SignedReciprocity.Cubic.RankTwo L r ∧
      ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
        (C c₁ * PowerSeries.map (SignedReciprocity.includeZ p) L.1 +
          C c₂ * PowerSeries.map (SignedReciprocity.includeZ p) L.2).order ≤ ↑(r + 3) := by
  have huniq := A.signedLPair_interpolates_unique hss hne η
  have h615 := A.sprung_conjecture_6_15 hss hne η hnonvan
  refine ⟨huniq, ?_, h615.1, h615.2.1, h615.2.2.1, h615.2.2.2.1, h615.2.2.2.2⟩
  intro α β hsum hprod n z hz
  exact rigid_sprungLogMatrix_interpolation_of_interpolates hss.2 huniq.1 hsum hprod hz

/-- **Headline Theorem 2B (Unconditional Sharpness of Both the Order-Gap Bound `1` and Cubic
Bound `r + 3` on Reciprocal Queues)**:
for every prime `p` and every nonzero `a ∈ p ℤ_[p]`, there exist reciprocal queues achieving
`(ord_X(L^♯), ord_X(L^♭)) = (1, 0)` (order gap `= 1`) and `ord_X(L^♭ - y L^♯) = 3` at `r = 0`
(cubic bound `= r + 3`). -/
theorem headline_sprung_order_bounds_sharp
    {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0) :
    (∃ (P : ℕ → ℤ_[p]⟦X⟧) (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧),
      SignedReciprocity.Queue p a P ∧ SignedReciprocity.FE p 1 P ∧
      (¬ SignedReciprocity.omega p 0 ∣ P 0) ∧ SignedReciprocity.Interpolates p a P w ∧
      w.1.order = 1 ∧ w.2.order = 0) ∧
    (∃ (Q : ℕ → ℤ_[p]⟦X⟧) (v : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) (y : ℤ_[p]),
      SignedReciprocity.Queue p a Q ∧ SignedReciprocity.FE p 1 Q ∧
      (¬ SignedReciprocity.omega p 1 ∣ Q 1) ∧ SignedReciprocity.Interpolates p a Q v ∧
      v.1.order = 0 ∧ (v.2 - C y * v.1).order = 3) :=
  ⟨SignedReciprocity.interpolant_sharp ha ha', SignedReciprocity.Cubic.sharp ha ha'⟩

/-- **Headline Theorem 3 (Sprung Conjecture 7.15 & Removal of the `L_p^{♯/♭} ≠ 0` Hypothesis in
Lei–Sujatha Theorem 1.2)**:
for every rational elliptic curve `W : WeierstrassCurve ℚ` with `HasGoodSupersingularReductionAt W p`
and `apTrace W p ≠ 0` (`(p, a_p) ∈ {(2, ±2), (3, ±3)}`), every modular-symbol attachment `A`, and
every tame character `η` with a nonzero cyclotomic projection, both signed Selmer duals `X_sharp`
and `X_flat` in the Kato–Coleman–Poitou–Tate exact sequences are `ℤ_[p]⟦X⟧`-torsion. -/
theorem headline_sprung_conjecture_7_15_and_lei_sujatha
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p)
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0)
    (η : TameDelta p →* ℤ_[p]ˣ)
    (hnonvan : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A.mazurTateQueue η n)
    {H1Iw X_sharp X_flat X_fine : Type*}
    [AddCommGroup H1Iw] [Module ℤ_[p]⟦X⟧ H1Iw]
    [AddCommGroup X_sharp] [Module ℤ_[p]⟦X⟧ X_sharp]
    [AddCommGroup X_flat] [Module ℤ_[p]⟦X⟧ X_flat]
    [AddCommGroup X_fine] [Module ℤ_[p]⟦X⟧ X_fine]
    (col_sharp col_flat : H1Iw →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧)
    (δ_sharp : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_sharp)
    (δ_flat : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_flat)
    (π_sharp : X_sharp →ₗ[ℤ_[p]⟦X⟧] X_fine)
    (π_flat : X_flat →ₗ[ℤ_[p]⟦X⟧] X_fine)
    (h_comp_sharp : ∀ z : H1Iw, δ_sharp (col_sharp z) = 0)
    (h_comp_flat : ∀ z : H1Iw, δ_flat (col_flat z) = 0)
    (h_exact_sharp : ∀ x : X_sharp, π_sharp x = 0 → ∃ r : ℤ_[p]⟦X⟧, δ_sharp r = x)
    (h_exact_flat : ∀ x : X_flat, π_flat x = 0 → ∃ r : ℤ_[p]⟦X⟧, δ_flat r = x)
    (h_fine : IsIwasawaTorsion ℤ_[p]⟦X⟧ X_fine)
    {z_Kato : H1Iw}
    (hkato_sharp : col_sharp z_Kato = (A.signedLPair hss hne η).1)
    (hkato_flat : col_flat z_Kato = (A.signedLPair hss hne η).2) :
    IsIwasawaTorsion ℤ_[p]⟦X⟧ X_sharp ∧ IsIwasawaTorsion ℤ_[p]⟦X⟧ X_flat :=
  A.sprung_conjecture_7_15_both_signs_torsion hss hne η hnonvan
    col_sharp col_flat δ_sharp δ_flat π_sharp π_flat
    h_comp_sharp h_comp_flat h_exact_sharp h_exact_flat h_fine hkato_sharp hkato_flat

/-- **Headline Theorem 4A (Unconditional Two-Row Mixed-Sign Determinant Nonvanishing
`W^♯ Z^♭ + W^♭ Z^♯ ≠ 0` on Reciprocal Queues)**:
at `p ∈ {2, 3}` with `0 ≠ a ∈ p ℤ_[p]`, any two nonzero reciprocal queues `P_W, P_Z` (allowing
distinct multipliers `u_W, u_Z`) have `W^♯ Z^♭ + W^♭ Z^♯ ≠ 0` with exact vanishing order in
`{r + s, r + s + 1}`. -/
theorem headline_two_row_mixed_sign_determinant
    {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    {PW PZ : ℕ → ℤ_[p]⟦X⟧} {uw uz : ℤ_[p]⟦X⟧}
    {W Z : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (hQW : SignedReciprocity.Queue p a PW) (hQZ : SignedReciprocity.Queue p a PZ)
    (hFEW : SignedReciprocity.FE p uw PW) (hFEZ : SignedReciprocity.FE p uz PZ)
    (hnW : ∃ n, ¬ SignedReciprocity.omega p n ∣ PW n)
    (hnZ : ∃ n, ¬ SignedReciprocity.omega p n ∣ PZ n)
    (hIW : SignedReciprocity.Interpolates p a PW W)
    (hIZ : SignedReciprocity.Interpolates p a PZ Z) :
    W.1 * Z.2 + W.2 * Z.1 ≠ 0 ∧
      ∃ r s : ℕ,
        (∀ i < r, coeff i W.1 = 0 ∧ coeff i W.2 = 0) ∧
        (coeff r W.1 ≠ 0 ∨ coeff r W.2 ≠ 0) ∧
        (∀ j < s, coeff j Z.1 = 0 ∧ coeff j Z.2 = 0) ∧
        (coeff s Z.1 ≠ 0 ∨ coeff s Z.2 ≠ 0) ∧
        ((r + s : ℕ) : ℕ∞) ≤ (W.1 * Z.2 + W.2 * Z.1).order ∧
        (W.1 * Z.2 + W.2 * Z.1).order ≤ ((r + s + 1 : ℕ) : ℕ∞) :=
  SignedReciprocity.TwoRowMixedSign.interpolant_mixed_sign_det_nonzero
    hp23 ha ha' hQW hQZ hFEW hFEZ hnW hnZ hIW hIZ

/-- **Headline Theorem 4B (Adachi Conjecture 2.21 at Nonzero Trace — Constant Sign Choices Over
Split or Inert Unramified Real Quadratic `F = ℚ(√D)`)**:
for rational elliptic curves `W, W_D : WeierstrassCurve ℚ` with good supersingular reduction at `p`
and `apTrace W_D p = ±apTrace W p ≠ 0` (covering both `p` split and `p` inert in unramified real
quadratic `F = ℚ(√D)` at `(p, a_p) ∈ {(2, ±2), (3, ±3)}`), combining
`sprung_conjecture_7_15_both_signs_torsion` on `W` and `W_D` with the `Gal(F/ℚ)` eigenspace
decomposition (`2`-torsion kernel) proves `IsIwasawaTorsion ℤ_[p]⟦X⟧` for both constant-sign
Selmer duals `X_F_sharp` and `X_F_flat`. -/
theorem headline_adachi_conjecture_2_21_nonzero_trace_constant_signs
    {W W_D : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A_W : EllipticModularSymbolAttachment W p)
    (A_Z : EllipticModularSymbolAttachment W_D p)
    (hss_W : HasGoodSupersingularReductionAt W p)
    (hss_Z : HasGoodSupersingularReductionAt W_D p)
    (htrace_pm : apTrace W_D p = apTrace W p ∨ apTrace W_D p = -apTrace W p)
    (hne_W : apTrace W p ≠ 0)
    (η_W η_Z : TameDelta p →* ℤ_[p]ˣ)
    (hnonvan_W : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A_W.mazurTateQueue η_W n)
    (hnonvan_Z : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A_Z.mazurTateQueue η_Z n)
    {H1Iw_W X_W_sharp X_W_flat X_W_fine : Type*}
    [AddCommGroup H1Iw_W] [Module ℤ_[p]⟦X⟧ H1Iw_W]
    [AddCommGroup X_W_sharp] [Module ℤ_[p]⟦X⟧ X_W_sharp]
    [AddCommGroup X_W_flat] [Module ℤ_[p]⟦X⟧ X_W_flat]
    [AddCommGroup X_W_fine] [Module ℤ_[p]⟦X⟧ X_W_fine]
    (col_W_sharp col_W_flat : H1Iw_W →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧)
    (δ_W_sharp : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_W_sharp)
    (δ_W_flat : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_W_flat)
    (π_W_sharp : X_W_sharp →ₗ[ℤ_[p]⟦X⟧] X_W_fine)
    (π_W_flat : X_W_flat →ₗ[ℤ_[p]⟦X⟧] X_W_fine)
    (h_comp_W_sharp : ∀ z : H1Iw_W, δ_W_sharp (col_W_sharp z) = 0)
    (h_comp_W_flat : ∀ z : H1Iw_W, δ_W_flat (col_W_flat z) = 0)
    (h_exact_W_sharp : ∀ x : X_W_sharp, π_W_sharp x = 0 → ∃ r : ℤ_[p]⟦X⟧, δ_W_sharp r = x)
    (h_exact_W_flat : ∀ x : X_W_flat, π_W_flat x = 0 → ∃ r : ℤ_[p]⟦X⟧, δ_W_flat r = x)
    (h_fine_W : IsIwasawaTorsion ℤ_[p]⟦X⟧ X_W_fine)
    {z_Kato_W : H1Iw_W}
    (hkato_W_sharp : col_W_sharp z_Kato_W = (A_W.signedLPair hss_W hne_W η_W).1)
    (hkato_W_flat : col_W_flat z_Kato_W = (A_W.signedLPair hss_W hne_W η_W).2)
    {H1Iw_Z X_Z_sharp X_Z_flat X_Z_fine : Type*}
    [AddCommGroup H1Iw_Z] [Module ℤ_[p]⟦X⟧ H1Iw_Z]
    [AddCommGroup X_Z_sharp] [Module ℤ_[p]⟦X⟧ X_Z_sharp]
    [AddCommGroup X_Z_flat] [Module ℤ_[p]⟦X⟧ X_Z_flat]
    [AddCommGroup X_Z_fine] [Module ℤ_[p]⟦X⟧ X_Z_fine]
    (col_Z_sharp col_Z_flat : H1Iw_Z →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧)
    (δ_Z_sharp : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_Z_sharp)
    (δ_Z_flat : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_Z_flat)
    (π_Z_sharp : X_Z_sharp →ₗ[ℤ_[p]⟦X⟧] X_Z_fine)
    (π_Z_flat : X_Z_flat →ₗ[ℤ_[p]⟦X⟧] X_Z_fine)
    (h_comp_Z_sharp : ∀ z : H1Iw_Z, δ_Z_sharp (col_Z_sharp z) = 0)
    (h_comp_Z_flat : ∀ z : H1Iw_Z, δ_Z_flat (col_Z_flat z) = 0)
    (h_exact_Z_sharp : ∀ x : X_Z_sharp, π_Z_sharp x = 0 → ∃ r : ℤ_[p]⟦X⟧, δ_Z_sharp r = x)
    (h_exact_Z_flat : ∀ x : X_Z_flat, π_Z_flat x = 0 → ∃ r : ℤ_[p]⟦X⟧, δ_Z_flat r = x)
    (h_fine_Z : IsIwasawaTorsion ℤ_[p]⟦X⟧ X_Z_fine)
    {z_Kato_Z : H1Iw_Z}
    (hkato_Z_sharp :
      col_Z_sharp z_Kato_Z =
        (A_Z.signedLPair hss_Z (by rcases htrace_pm with h | h <;> omega) η_Z).1)
    (hkato_Z_flat :
      col_Z_flat z_Kato_Z =
        (A_Z.signedLPair hss_Z (by rcases htrace_pm with h | h <;> omega) η_Z).2)
    {X_F_sharp X_F_flat : Type*}
    [AddCommGroup X_F_sharp] [Module ℤ_[p]⟦X⟧ X_F_sharp]
    [AddCommGroup X_F_flat] [Module ℤ_[p]⟦X⟧ X_F_flat]
    (decomp_sharp : X_F_sharp →ₗ[ℤ_[p]⟦X⟧] X_W_sharp × X_Z_sharp)
    (decomp_flat : X_F_flat →ₗ[ℤ_[p]⟦X⟧] X_W_flat × X_Z_flat)
    (hker_sharp : ∀ x : X_F_sharp, decomp_sharp x = 0 → (2 : ℤ_[p]⟦X⟧) • x = 0)
    (hker_flat : ∀ x : X_F_flat, decomp_flat x = 0 → (2 : ℤ_[p]⟦X⟧) • x = 0) :
    IsIwasawaTorsion ℤ_[p]⟦X⟧ X_F_sharp ∧ IsIwasawaTorsion ℤ_[p]⟦X⟧ X_F_flat := by
  have hne_Z : apTrace W_D p ≠ 0 := by rcases htrace_pm with h | h <;> omega
  have hW := A_W.sprung_conjecture_7_15_both_signs_torsion hss_W hne_W η_W hnonvan_W
    col_W_sharp col_W_flat δ_W_sharp δ_W_flat π_W_sharp π_W_flat
    h_comp_W_sharp h_comp_W_flat h_exact_W_sharp h_exact_W_flat h_fine_W
    hkato_W_sharp hkato_W_flat
  have hZ := A_Z.sprung_conjecture_7_15_both_signs_torsion hss_Z hne_Z η_Z hnonvan_Z
    col_Z_sharp col_Z_flat δ_Z_sharp δ_Z_flat π_Z_sharp π_Z_flat
    h_comp_Z_sharp h_comp_Z_flat h_exact_Z_sharp h_exact_Z_flat h_fine_Z
    hkato_Z_sharp hkato_Z_flat
  have h2_ne : (2 : ℤ_[p]⟦X⟧) ≠ 0 := by
    intro h0
    have hc := congrArg (constantCoeff (R := ℤ_[p])) h0
    change (2 : ℤ_[p]) = 0 at hc
    exact (by norm_num : (2 : ℤ_[p]) ≠ 0) hc
  exact ⟨iwasawaTorsion_of_quadratic_eigenspace_decomposition h2_ne decomp_sharp hker_sharp hW.1 hZ.1,
    iwasawaTorsion_of_quadratic_eigenspace_decomposition h2_ne decomp_flat hker_flat hW.2 hZ.2⟩

/-- **Headline Theorem 4C (Adachi Conjecture 2.21 at Nonzero Trace — Opposite Split Mixed Signs
`(♯, ♭)` and `(♭, ♯)` Over Split Real Quadratic `F = ℚ(√D)`)**:
whenever `apTrace W_D p = apTrace W p ≠ 0` (`p ∈ {2, 3}` split in `F = ℚ(√D)`), the two-row
mixed-sign determinant nonvanishing `W^♯ Z^♭ + W^♭ Z^♯ ≠ 0` forces both opposite split mixed-sign
Selmer duals `X_sharp_flat` and `X_flat_sharp` to be `ℤ_[p]⟦X⟧`-torsion. -/
theorem headline_adachi_conjecture_2_21_split_mixed_signs
    {W W_D : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A_W : EllipticModularSymbolAttachment W p)
    (A_Z : EllipticModularSymbolAttachment W_D p)
    (hss_W : HasGoodSupersingularReductionAt W p)
    (hss_Z : HasGoodSupersingularReductionAt W_D p)
    (htrace_eq : apTrace W_D p = apTrace W p)
    (hne : apTrace W p ≠ 0)
    (η_W η_Z : TameDelta p →* ℤ_[p]ˣ)
    (hnonvan_W : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A_W.mazurTateQueue η_W n)
    (hnonvan_Z : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A_Z.mazurTateQueue η_Z n)
    {H1IwF X_sharp_flat X_flat_sharp X_fine : Type*}
    [AddCommGroup H1IwF] [Module ℤ_[p]⟦X⟧ H1IwF]
    [AddCommGroup X_sharp_flat] [Module ℤ_[p]⟦X⟧ X_sharp_flat]
    [AddCommGroup X_flat_sharp] [Module ℤ_[p]⟦X⟧ X_flat_sharp]
    [AddCommGroup X_fine] [Module ℤ_[p]⟦X⟧ X_fine]
    (col_sf col_fs : H1IwF →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧)
    (δ_sf : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_sharp_flat)
    (δ_fs : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_flat_sharp)
    (π_sf : X_sharp_flat →ₗ[ℤ_[p]⟦X⟧] X_fine)
    (π_fs : X_flat_sharp →ₗ[ℤ_[p]⟦X⟧] X_fine)
    (h_comp_sf : ∀ z : H1IwF, δ_sf (col_sf z) = 0)
    (h_comp_fs : ∀ z : H1IwF, δ_fs (col_fs z) = 0)
    (h_exact_sf : ∀ x : X_sharp_flat, π_sf x = 0 → ∃ v : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧, δ_sf v = x)
    (h_exact_fs : ∀ x : X_flat_sharp, π_fs x = 0 → ∃ v : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧, δ_fs v = x)
    (h_fine : IsIwasawaTorsion ℤ_[p]⟦X⟧ X_fine)
    {z_E z_ED : H1IwF} {s₁ s₂ : ℤ_[p]⟦X⟧} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hzE_sf : col_sf z_E =
      (s₁ * (A_W.signedLPair hss_W hne η_W).1, s₁ * (A_W.signedLPair hss_W hne η_W).2))
    (hzED_sf : col_sf z_ED =
      (s₂ * (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).1,
        -(s₂ * (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).2)))
    (hzE_fs : col_fs z_E =
      (s₁ * (A_W.signedLPair hss_W hne η_W).2, s₁ * (A_W.signedLPair hss_W hne η_W).1))
    (hzED_fs : col_fs z_ED =
      (s₂ * (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).2,
        -(s₂ * (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).1))) :
    IsIwasawaTorsion ℤ_[p]⟦X⟧ X_sharp_flat ∧ IsIwasawaTorsion ℤ_[p]⟦X⟧ X_flat_sharp :=
  adachi_conjecture_2_21_split_mixed_signs A_W A_Z hss_W hss_Z htrace_eq hne η_W η_Z
    hnonvan_W hnonvan_Z col_sf col_fs δ_sf δ_fs π_sf π_fs
    h_comp_sf h_comp_fs h_exact_sf h_exact_fs h_fine hs₁ hs₂ hzE_sf hzED_sf hzE_fs hzED_fs

/-- **Headline Theorem 5 (Unconditional Pointwise Obstruction to Sprung 2017's Printed `p = 2`
Hatted Completion, Including First-Layer `m = 0` Failure)**:
in any Hausdorff topological algebraically closed field `K` of characteristic zero (such as `ℂ_[2]`):
1. For every nonzero integral dyadic queue `P` with `a ∈ {2, -2}` and Frobenius roots `α, β ∈ K`
   (`α + β = a`, `α * β = 2`, `α ≠ β`), there exists `n : ℕ` above which at most one level can avoid
   a pointwise primitive-root interpolation conflict (`Conflict P a α β m ∨ Conflict P a α β l`
   for all `n < m < l`);
2. Whenever `α + β = -2`, `α * β = 2`, `α ≠ β`, and `P' 1 0 = 1, P' 1 1 = -1`, the conflict occurs
   already at the very first nontrivial layer `m = 0` (`Conflict P' (-2) α β 0`). -/
theorem headline_sprung_2017_dyadic_hatted_obstruction
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [TopologicalSpace K] [T2Space K]
    {P : ℕ → ℕ → ℤ} {a : ℤ} {α β : K}
    (ha : a = 2 ∨ a = -2) (hq : DyadicHattedCompletion.Queue a P)
    (hne : ∃ i j : ℕ, j < 2 ^ i ∧ P i j ≠ 0)
    (hs : α + β = (a : K)) (hp : α * β = 2) (hd : α ≠ β) :
    (∃ n : ℕ, ∀ m l : ℕ, n < m → m < l →
      DyadicHattedCompletion.Conflict P a α β m ∨
        DyadicHattedCompletion.Conflict P a α β l) ∧
    (∀ (P' : ℕ → ℕ → ℤ), α + β = (-2 : K) → P' 1 0 = 1 → P' 1 1 = -1 →
      DyadicHattedCompletion.Conflict P' (-2) α β 0) :=
  ⟨DyadicHattedCompletion.obstruction ha hq hne hs hp hd,
    fun _ hs' hp0 hp1 ↦ DyadicHattedCompletion.firstLayer hs' hp hd hp0 hp1⟩

/-- **Headline Theorem 6A (Unconditional `0-sorry` Rational Elliptic Curve Witnesses Across All
Five Supersingular Trace Regimes)**:
`curve5077a1` (`y^2 + y = x^3 - 7 x + 6`, `Δ = 5077` prime) and `curve17747`
(`y^2 + y = x^3 + 5 x - 5`, `Δ = -17747`, `|Δ|` prime) unconditionally realize all four nonzero
supersingular trace regimes `(2, -2)`, `(2, +2)`, `(3, -3)`, `(3, +3)` together with the zero-trace
regime `(5, 0)`. -/
theorem headline_elliptic_witnesses_all_five_supersingular_regimes :
    (letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
     HasGoodSupersingularReductionAt curve5077a1 2 ∧ apTrace curve5077a1 2 = -2 ∧
     HasGoodSupersingularReductionAt curve17747 2 ∧ apTrace curve17747 2 = 2) ∧
    (letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     HasGoodSupersingularReductionAt curve5077a1 3 ∧ apTrace curve5077a1 3 = -3 ∧
     HasGoodSupersingularReductionAt curve17747 3 ∧ apTrace curve17747 3 = 3) ∧
    (letI : Fact (Nat.Prime 5) := ⟨by decide⟩
     HasGoodSupersingularReductionAt curve17747 5 ∧ apTrace curve17747 5 = 0) :=
  ⟨⟨curve5077a1_good_supersingular_two.1, curve5077a1_good_supersingular_two.2,
    curve17747_good_supersingular_two.1, curve17747_good_supersingular_two.2⟩,
   ⟨curve5077a1_good_supersingular_three.1, curve5077a1_good_supersingular_three.2,
    curve17747_good_supersingular_three.1, curve17747_good_supersingular_three.2⟩,
   curve17747_good_supersingular_five⟩

/-- **Headline Theorem 6B (Unconditional `0-sorry` Non-Vacuity Witnesses for Reciprocal Queues,
Signed Interpolants, and Two-Row Mixed-Sign Determinants at `(p, a_p) = (2, -2)` and `(3, -3)`)**:
explicitly inhabits all queue, functional-equation, nonvanishing, cubic-independence, and two-row
mixed-sign determinant hypotheses over `ℤ_[2]⟦X⟧` (`a = -2`) and `ℤ_[3]⟦X⟧` (`a = -3`). -/
theorem headline_nonvacuous_reciprocal_queue_and_mixed_det_witnesses :
    (letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
     ∃ (P : ℕ → ℤ_[2]⟦X⟧) (w : ℤ_[2]⟦X⟧ × ℤ_[2]⟦X⟧),
       SignedReciprocity.Queue 2 (-2 : ℤ_[2]) P ∧
       SignedReciprocity.FE 2 1 P ∧
       (¬ SignedReciprocity.omega 2 0 ∣ P 0) ∧
       SignedReciprocity.Interpolates 2 (-2 : ℤ_[2]) P w ∧
       w.1 ≠ 0 ∧ w.2 ≠ 0 ∧
       w.1 * w.2 + w.2 * w.1 ≠ 0) ∧
    (letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     ∃ (P : ℕ → ℤ_[3]⟦X⟧) (w : ℤ_[3]⟦X⟧ × ℤ_[3]⟦X⟧),
       SignedReciprocity.Queue 3 (-3 : ℤ_[3]) P ∧
       SignedReciprocity.FE 3 1 P ∧
       (¬ SignedReciprocity.omega 3 0 ∣ P 0) ∧
       SignedReciprocity.Interpolates 3 (-3 : ℤ_[3]) P w ∧
       w.1 ≠ 0 ∧ w.2 ≠ 0 ∧
       w.1 * w.2 + w.2 * w.1 ≠ 0) := by
  constructor
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ha2 : (2 : ℤ_[2]) ∣ (-2 : ℤ_[2]) := ⟨-1, by norm_num⟩
    have ha2_ne : (-2 : ℤ_[2]) ≠ 0 := by norm_num
    obtain ⟨P, w, hQ, hFE, hn0, hI, _, _⟩ := SignedReciprocity.interpolant_sharp ha2 ha2_ne
    obtain ⟨hw1, hw2, _, _⟩ := SignedReciprocity.interpolant_nonzero ha2 ha2_ne hQ hFE ⟨0, hn0⟩ hI
    have hdet := (SignedReciprocity.TwoRowMixedSign.interpolant_mixed_sign_det_nonzero
      (Or.inl rfl) ha2 ha2_ne hQ hQ hFE hFE ⟨0, hn0⟩ ⟨0, hn0⟩ hI hI).1
    exact ⟨P, w, hQ, hFE, hn0, hI, hw1, hw2, hdet⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have ha3 : (3 : ℤ_[3]) ∣ (-3 : ℤ_[3]) := ⟨-1, by norm_num⟩
    have ha3_ne : (-3 : ℤ_[3]) ≠ 0 := by norm_num
    obtain ⟨P, w, hQ, hFE, hn0, hI, _, _⟩ := SignedReciprocity.interpolant_sharp ha3 ha3_ne
    obtain ⟨hw1, hw2, _, _⟩ := SignedReciprocity.interpolant_nonzero ha3 ha3_ne hQ hFE ⟨0, hn0⟩ hI
    have hdet := (SignedReciprocity.TwoRowMixedSign.interpolant_mixed_sign_det_nonzero
      (Or.inr rfl) ha3 ha3_ne hQ hQ hFE hFE ⟨0, hn0⟩ ⟨0, hn0⟩ hI hI).1
    exact ⟨P, w, hQ, hFE, hn0, hI, hw1, hw2, hdet⟩


/-- **Headline Theorem 7A (Analytic Rohrlich-Type Cyclotomic Nonvanishing, Signed Nonvanishing at
Both `A = 0` and `A ≠ 0`, Sharp Order Gap `≤ 1`, and Cubic `ℂ_[p]`-Independence `≤ r + 3` Directly
on Mathlib `CuspForm (Gamma0 N) 2` — Zero Rohrlich or Functional-Equation Premises)**:
for every actual weight-2 cusp form `f : CuspForm (CongruenceSubgroup.Gamma0 N) 2` (`p ∤ N`,
`(p, c) ∈ {(2, 2), (3, 1)}`) satisfying the Fricke involution `f(-1/(N z)) = -w N z^2 f(z)`
(`w ∈ {±1}`) and normalized Fourier bound `‖a_n / n‖^8 n^3 ≤ C^8` (`a_1 = 1`), and every parity sign
`e ∈ {±1}` (with canonical cyclotomic generator `g = 1 + p^c`):
1. In every residue progression `n = 9 + j + 64 k` (`k ≥ K`), there exists a primitive character
   `v ∈ (ℤ / p^{n+1} ℤ)^×` at which `f`'s character-weighted modular symbol is nonzero;
2. For every `A ∈ p ℤ_[p]` (both `A = 0` and `A ≠ 0`) and every integral pair `V ∈ ℤ_[p]⟦X⟧²`
   interpolating `f`'s character-weighted modular symbols via Sprung's uncompleted step product,
   both `V.1 ≠ 0` and `V.2 ≠ 0`;
3. Whenever `A ≠ 0`, `|ord_X(V.1) - ord_X(V.2)| ≤ 1` and `ord_X(c₁ V.1 + c₂ V.2) ≤ r + 3` for all
   `(c₁, c₂) ∈ ℂ_[p]² \ {(0, 0)}`. -/
theorem headline_cuspform_rohrlich_and_sprung_6_15
    {N p c : ℕ} [NeZero N] [Fact p.Prime]
    (hp : FrickeInterpolation.Small p c) (hN : ¬ p ∣ N)
    {C : ℝ} {w e : ℂ} {f : FrickeForms.S2 N}
    (hf : FrickeForms.Fricke f w)
    (ha : SplitSymbol.Coeff (FrickeForms.coeffs f) C)
    (hw : FrickeInterpolation.Sign w) (he : FrickeInterpolation.Sign e) :
    (∀ j : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, n = 9 + j + 64 * k →
      ∃ v : ZMod (p ^ (n + 1)), IsUnit v ∧
        FrickeInterpolation.dft
          (FrickeInterpolation.baseValues (FrickeForms.coeffs f) (FrickeForms.kappa N)
            w e N (1 + p ^ c) c) v ≠ 0) ∧
    (∀ {ι : ℂ →+* ℂ_[p]} {D : ℕ → ℂ_[p]} (_hD : ∀ n, D (n + 1) ≠ 0)
       {A : ℤ_[p]} (_hA : (p : ℤ_[p]) ∣ A) {V : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧},
       FrickeInterpolation.Moments (FrickeForms.coeffs f) (FrickeForms.kappa N)
         w e N (1 + p ^ c) c ι D (FrickeInterpolation.output p A V) →
       V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
         (A ≠ 0 →
           V.1.order ≤ V.2.order + 1 ∧ V.2.order ≤ V.1.order + 1 ∧
           ∃ r : ℕ, SignedReciprocity.Cubic.RankTwo V r ∧
             ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
               (PowerSeries.C c₁ * PowerSeries.map (SignedReciprocity.includeZ p) V.1 +
                 PowerSeries.C c₂ * PowerSeries.map (SignedReciprocity.includeZ p) V.2).order ≤
                 ↑(r + 3))) := by
  have hg := FrickeInterpolation.canonical hp
  refine ⟨fun j ↦ FrickeForms.primitive_nonvanishing hp hg hf ha hw he hN j, ?_⟩
  intro ι D hD A hA V hM
  have hsc := FrickeForms.signed_cusp hp hg hf ha hw he hN hD hA hM
  refine ⟨hsc.1, hsc.2.1, fun hAne ↦ ?_⟩
  have h615 := FrickeForms.signed_cusp_sprung_6_15 hp hg hf ha hw he hN hD hA hAne hM
  exact ⟨h615.2.2.1, h615.2.2.2.1, h615.2.2.2.2⟩

/-- **Headline Theorem 7B (Two-Cusp-Form Split Mixed-Sign Determinant Nonvanishing
`V^♯ W^♭ + V^♭ W^♯ ≠ 0` and Adachi Split Mixed-Sign Iwasawa Torsion Directly on Mathlib
`CuspForm (Gamma0 N₁) 2 × CuspForm (Gamma0 N₂) 2` — Zero Rohrlich or Functional-Equation
Premises)**:
for any two normalized Fricke weight-2 cusp forms `f₁ : CuspForm (Gamma0 N₁) 2` (`p ∤ N₁`) and
`f₂ : CuspForm (Gamma0 N₂) 2` (`p ∤ N₂`) sharing the same nonzero supersingular trace
`0 ≠ A ∈ p ℤ_[p]` (`(p, c) ∈ {(2, 2), (3, 1)}`), their signed interpolants `V, W_pair ∈ ℤ_[p]⟦X⟧²`
satisfy `V.1 * W_pair.2 + V.2 * W_pair.1 ≠ 0` with exact vanishing order in `{r + s, r + s + 1}`,
and any opposite split mixed-sign Poitou–Tate Selmer dual `X_mixed` attached to `(V, W_pair)` is
`ℤ_[p]⟦X⟧`-torsion. -/
theorem headline_cuspform_two_form_mixed_sign_det_and_adachi
    {N₁ N₂ p c : ℕ} [NeZero N₁] [NeZero N₂] [Fact p.Prime]
    (hp : FrickeInterpolation.Small p c) (hN₁ : ¬ p ∣ N₁) (hN₂ : ¬ p ∣ N₂)
    {C₁ C₂ : ℝ} {w₁ w₂ e₁ e₂ : ℂ}
    {f₁ : FrickeForms.S2 N₁} {f₂ : FrickeForms.S2 N₂}
    (hf₁ : FrickeForms.Fricke f₁ w₁) (hf₂ : FrickeForms.Fricke f₂ w₂)
    (ha₁ : SplitSymbol.Coeff (FrickeForms.coeffs f₁) C₁)
    (ha₂ : SplitSymbol.Coeff (FrickeForms.coeffs f₂) C₂)
    (hw₁ : FrickeInterpolation.Sign w₁) (hw₂ : FrickeInterpolation.Sign w₂)
    (he₁ : FrickeInterpolation.Sign e₁) (he₂ : FrickeInterpolation.Sign e₂)
    {ι : ℂ →+* ℂ_[p]} {D₁ D₂ : ℕ → ℂ_[p]}
    (hD₁ : ∀ n, D₁ (n + 1) ≠ 0) (hD₂ : ∀ n, D₂ (n + 1) ≠ 0)
    {A : ℤ_[p]} (hA : (p : ℤ_[p]) ∣ A) (hA_ne : A ≠ 0)
    {V W_pair : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (h₁ : FrickeInterpolation.Moments (FrickeForms.coeffs f₁) (FrickeForms.kappa N₁)
      w₁ e₁ N₁ (1 + p ^ c) c ι D₁ (FrickeInterpolation.output p A V))
    (h₂ : FrickeInterpolation.Moments (FrickeForms.coeffs f₂) (FrickeForms.kappa N₂)
      w₂ e₂ N₂ (1 + p ^ c) c ι D₂ (FrickeInterpolation.output p A W_pair)) :
    (V.1 * W_pair.2 + V.2 * W_pair.1 ≠ 0 ∧
      ∃ r s : ℕ,
        (∀ i < r, coeff i V.1 = 0 ∧ coeff i V.2 = 0) ∧
        (coeff r V.1 ≠ 0 ∨ coeff r V.2 ≠ 0) ∧
        (∀ j < s, coeff j W_pair.1 = 0 ∧ coeff j W_pair.2 = 0) ∧
        (coeff s W_pair.1 ≠ 0 ∨ coeff s W_pair.2 ≠ 0) ∧
        ((r + s : ℕ) : ℕ∞) ≤ (V.1 * W_pair.2 + V.2 * W_pair.1).order ∧
        (V.1 * W_pair.2 + V.2 * W_pair.1).order ≤ ((r + s + 1 : ℕ) : ℕ∞)) ∧
    (∀ {H1IwF X_mixed X_fine : Type*}
       [AddCommGroup H1IwF] [Module ℤ_[p]⟦X⟧ H1IwF]
       [AddCommGroup X_mixed] [Module ℤ_[p]⟦X⟧ X_mixed]
       [AddCommGroup X_fine] [Module ℤ_[p]⟦X⟧ X_fine]
       (col : H1IwF →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧)
       (δ : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_mixed)
       (π : X_mixed →ₗ[ℤ_[p]⟦X⟧] X_fine),
       (∀ z : H1IwF, δ (col z) = 0) →
       (∀ x : X_mixed, π x = 0 → ∃ v : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧, δ v = x) →
       IsIwasawaTorsion ℤ_[p]⟦X⟧ X_fine →
       ∀ {z₁ z₂ : H1IwF} {s₁ s₂ : ℤ_[p]⟦X⟧}, s₁ ≠ 0 → s₂ ≠ 0 →
         col z₁ = (s₁ * V.1, s₁ * V.2) →
         col z₂ = (s₂ * W_pair.1, -(s₂ * W_pair.2)) →
         IsIwasawaTorsion ℤ_[p]⟦X⟧ X_mixed) ∧
    SplitSymbol.Coeff (fun n ↦ if n = 0 then (1 : ℂ) else 0) 1 := by
  have hg := FrickeInterpolation.canonical hp
  have hdet := FrickeForms.signed_cusp_two_form_mixed_sign_det
    hp hg hg hf₁ hf₂ ha₁ ha₂ hw₁ hw₂ he₁ he₂ hN₁ hN₂ hD₁ hD₂ hA hA_ne h₁ h₂
  refine ⟨hdet, ?_, SplitSymbol.witness⟩
  intro H1IwF X_mixed X_fine _ _ _ _ _ _ col δ π hcomp hexact hfine z₁ z₂ s₁ s₂ hs₁ hs₂ hz₁ hz₂
  exact iwasawaTorsion_of_split_mixed_sign_poitou_tate col δ π hcomp hexact hfine hs₁ hs₂ hz₁ hz₂
    hdet.1

end TruthMines.SprungChromaticConjectures
