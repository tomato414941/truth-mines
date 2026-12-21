module

public import TruthMines.SprungChromaticConjectures.EllipticCurveAndHasse
public import TruthMines.SprungChromaticConjectures.SprungLogarithmAndInterpolation
public import TruthMines.SprungChromaticConjectures.ReciprocalQueueAndInterpolant
public import TruthMines.SprungChromaticConjectures.CuspFormNonvanishing
public import TruthMines.SprungChromaticConjectures.CuspFormSignedExistence
public import TruthMines.SprungChromaticConjectures.EllipticModularLFunctionBridge

/-!
# Headline Theorems: Chromatic Signed `p`-Adic `L`-Pair Nonvanishing, Sharp Order Gap `≤ 1`,
  Uniform Cubic Independence `≤ r + 3`, and Two-Curve Split Mixed-Sign Determinants

This module exports the top-level theorems of `TruthMines/SprungChromaticConjectures/` (`0 sorry`,
`0 native_decide`, standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only):

1. **`headline_elliptic_sprung_6_15`** (Analytic resolution of **F. Sprung, *J. Number Theory*
   132(7), 1483–1506 (2012), Conjecture 6.15, p. 1500**, *"Both $L_p^\sharp(E, \Upsilon)$ and
   $L_p^\flat(E, \Upsilon)$ are non-zero"*, modulo classical modularity of `W : WeierstrassCurve ℚ`
   and the level-independent Néron period scalar):
   Directly from Mathlib's `WeierstrassCurve.LFunction` matched to a Fricke cusp form
   `f : CuspForm (Gamma0 N) 2` (`¬ p ∣ N`, `w ∈ {±1}`)—with zero custom elliptic attachment
   structure, zero period or interpolant hypothesis, zero Fourier-growth or Hecke hypothesis, zero
   Rohrlich nonvanishing hypothesis, and zero signed functional-equation hypothesis—constructs the
   unique bounded signed pair `V : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧` interpolating `W`'s intrinsic
   modular-symbol table `WeierstrassSigned.symbols W N w η`, establishes its two-way (`↔`)
   primitive-root evaluation equivalence with Sprung's rigid-analytic `sprungLogMatrix`, and proves
   `V.1 ≠ 0`, `V.2 ≠ 0`, `|ord_X(V.1) - ord_X(V.2)| ≤ 1`, and uniform `GL₂(ℂ_[p])`-invariant cubic
   linear independence `ord_X(c₁ V.1 + c₂ V.2) ≤ r + 3` across all four nonzero supersingular trace
   regimes `(p, apTrace W p) ∈ {(2, ±2), (3, ±3)}` and all tame characters `η : TameDelta p →* ℤ_[p]ˣ`,
   along with `Nonempty (ℂ →+* ℂ_[p])`.
2. **`headline_elliptic_two_curve_mixed_sign_det`** (Analytic two-row mixed-sign determinant
   nonvanishing `V₁^♯ V₂^♭ + V₁^♭ V₂^♯ ≠ 0` underlying the opposite split mixed-sign nonzero-trace
   cases of **T. Adachi, `arXiv:2611.32770v1` (Nov 25, 2026), Conjecture 2.21, p. 16**):
   For any two modular rational elliptic curves `W₁, W₂ : WeierstrassCurve ℚ` sharing the same
   nonzero supersingular trace `apTrace W₂ p = apTrace W₁ p ≠ 0` (`(p, a_p) ∈ {(2, ±2), (3, ±3)}`)
   with single-scalar period-normalized modular symbols (`d₁, d₂ ≠ 0`), constructs both unique
   integral signed pairs `V₁, V₂ ∈ ℤ_[p]⟦X⟧²` (with two-way `↔` `sprungLogMatrix` evaluation
   equivalence) and proves `V₁.1 * V₂.2 + V₁.2 * V₂.1 ≠ 0` with exact vanishing order in
   `{r + s, r + s + 1}`.
3. **`headline_reciprocal_queue_sharp_bounds_and_witnesses`**:
   Unconditional `ℤ_[p]⟦X⟧` reciprocal-queue existence, uniqueness, two-way (`↔`) primitive-root
   `sprungLogMatrix` evaluation equivalence for integer traces `a ∈ p ℤ`, simultaneous nonvanishing,
   sharp order gap `≤ 1`, `GL₂(ℂ_[p])`-invariant cubic independence `≤ r + 3`, Hensel sharpness
   witnesses achieving both `+1` and `+3`, two-row mixed-sign determinant nonvanishing at
   `p ∈ {2, 3}`, concrete `WeierstrassCurve ℚ` witnesses `curve5077a1` and `curve17747` realizing
   all four nonzero supersingular regimes `(2, ±2)` and `(3, ±3)`, and inhabited reciprocal-queue
   witnesses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open PowerSeries Matrix WeierstrassCurve

namespace TruthMines.SprungChromaticConjectures

/-- **Headline Theorem 1 (Period-Free Chromatic Signed `p`-Adic `L`-Pair Construction, Two-Way `↔`
Rigid-Analytic `Log_{α,β}` Equivalence, Simultaneous Nonvanishing, Sharp Order Gap `≤ 1`, and
Uniform Cubic `ℂ_[p]`-Linear Independence `≤ r + 3` for Modular Rational Elliptic Curves —
Analytic Content of Sprung 2012, Conjecture 6.15)**:
for every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with good
supersingular reduction at prime `p` and `apTrace W p ≠ 0`, every level `N` (`[NeZero N]`,
`¬ p ∣ N`), every Fricke sign `w ∈ {1, -1}`, every weight-2 cusp form
`f : CuspForm (CongruenceSubgroup.Gamma0 N) 2` satisfying `f(-1 / (N z)) = -w N z^2 f(z)` and
`∀ j ≠ 0, coeff j (qExpansion 1 f) = (W.LFunction j : ℂ)`, and every tame character
`η : TameDelta p →* ℤ_[p]ˣ`:
1. `Nonempty (ℂ →+* ℂ_[p])`, `(p, apTrace W p) ∈ {(2, ±2), (3, ±3)}`, and every element of
   `TameDelta p` is `1` or `-1`;
2. For every field embedding `ι : ℂ →+* ℂ_[p]`, there exists a unique bounded signed pair
   `V : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧` interpolating `WeierstrassSigned.symbols W N w η`, and for all
   distinct Frobenius roots `α, β ∈ ℂ_[p]` (`α + β = apTrace W p`, `α * β = p`, `α ≠ β`),
   `CuspSigned.Interpolation` is equivalent (`↔`) to Sprung's rigid-analytic `sprungLogMatrix`
   evaluation formula at all primitive `p^{m+1}`-th roots of unity;
3. Both `V.1 ≠ 0` and `V.2 ≠ 0`, with `V.1.order ≤ V.2.order + 1` and `V.2.order ≤ V.1.order + 1`;
4. `V.1` and `V.2` are `ℂ_[p]`-linearly independent with `ord_X(c₁ V.1 + c₂ V.2) ≤ r + 3` for all
   `(c₁, c₂) ∈ ℂ_[p]² \ {(0, 0)}`. -/
theorem headline_elliptic_sprung_6_15
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p N : ℕ} [Fact p.Prime] [NeZero N]
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0) (hN : ¬ p ∣ N)
    {w : ℂ} (hw : FrickeInterpolation.Sign w)
    {f : FrickeForms.S2 N} (hf : FrickeForms.Fricke f w)
    (hm : ∀ j : ℕ, j ≠ 0 → PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (W.LFunction j : ℂ))
    (η : TameDelta p →* ℤ_[p]ˣ) :
    Nonempty (ℂ →+* ℂ_[p]) ∧
    ((p = 2 ∧ (apTrace W p = 2 ∨ apTrace W p = -2)) ∨
      (p = 3 ∧ (apTrace W p = 3 ∨ apTrace W p = -3))) ∧
    (∀ u : TameDelta p, u = 1 ∨ u = -1) ∧
    ∀ ι : ℂ →+* ℂ_[p],
      ∃ V : CuspSigned.SeriesPair p,
        CuspSigned.Interpolation (WeierstrassSigned.symbols W N w η) ι (apTrace W p) V ∧
        (∀ U, CuspSigned.Interpolation (WeierstrassSigned.symbols W N w η) ι (apTrace W p) U →
          U = V) ∧
        (∀ (α β : ℂ_[p]), α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) → α ≠ β →
          (CuspSigned.Interpolation (WeierstrassSigned.symbols W N w η) ι (apTrace W p) V ↔
            ∃ hB : CuspSigned.Bounded V,
              ∀ (m : ℕ) (v : ZMod (p ^ (m + 1))) (hv : IsUnit v),
                let hs := SignedReciprocity.root_small
                  (((FrickeInterpolation.root_char v hv).map_of_injective ι.injective).pow_eq_one)
                ![evalDiscHom hs (boundedFirstToDisc hB),
                    evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
                    (sprungLogMatrix ℂ_[p] p (apTrace W p) (Fact.out : p.Prime)
                      (padicComplex_norm_p p) hss.2 α β).map (evalDiscHom hs) =
                  ![(α⁻¹) ^ (m + 1 + sprungCExp p) *
                      ι (FrickeInterpolation.dft (WeierstrassSigned.symbols W N w η (m + 1)) v),
                    (β⁻¹) ^ (m + 1 + sprungCExp p) *
                      ι (FrickeInterpolation.dft (WeierstrassSigned.symbols W N w η (m + 1)) v)])) ∧
        V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
        V.1.order ≤ V.2.order + 1 ∧ V.2.order ≤ V.1.order + 1 ∧
        ∃ r : ℕ,
          (∀ i < r, PowerSeries.coeff i V.1 = 0 ∧ PowerSeries.coeff i V.2 = 0) ∧
          (PowerSeries.coeff r V.1 ≠ 0 ∨ PowerSeries.coeff r V.2 ≠ 0) ∧
          ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
            (C c₁ * V.1 + C c₂ * V.2).order ≤ ↑(r + 3) := by
  refine ⟨exists_complex_to_padicComplex_ringHom p,
    nonzero_supersingular_trace_classification W p hss hne,
    WeierstrassSigned.tameDelta_eq_one_or_neg_one hss hne, fun ι ↦ ?_⟩
  exact (WeierstrassSigned.exceptional_with_cubic hss hne hN hw hf hm η ι).2

/-- **Headline Theorem 2 (Two-Curve Period-Normalized Chromatic Signed Construction, Two-Way `↔`
Rigid-Analytic `Log_{α,β}` Equivalence, and Split Mixed-Sign Determinant Nonvanishing
`V₁^♯ V₂^♭ + V₁^♭ V₂^♯ ≠ 0` — Analytic Determinant Step of Adachi 2026, Conjecture 2.21 at
Nonzero Trace)**:
for any two modular rational elliptic curves `W₁, W₂ : WeierstrassCurve ℚ` (`[W₁.IsElliptic]`,
`[W₂.IsElliptic]`) sharing the same nonzero supersingular trace `apTrace W₂ p = apTrace W₁ p ≠ 0`
(`(p, a_p) ∈ {(2, ±2), (3, ±3)}`), with single-scalar period-normalized modular symbols
`b₁, b₂ : ∀ n, ZMod (p^n) → ℤ_[p]` (`d₁, d₂ ≠ 0`), constructs both unique integral signed pairs
`V₁, V₂ ∈ ℤ_[p]⟦X⟧²`, proves their two-way (`↔`) `sprungLogMatrix` primitive-root evaluation
equivalence, and proves `V₁.1 * V₂.2 + V₁.2 * V₂.1 ≠ 0` with exact vanishing order in
`{r + s, r + s + 1}`. -/
theorem headline_elliptic_two_curve_mixed_sign_det
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic]
    {p N₁ N₂ : ℕ} [Fact p.Prime] [NeZero N₁] [NeZero N₂]
    (hss₁ : HasGoodSupersingularReductionAt W₁ p)
    (hss₂ : HasGoodSupersingularReductionAt W₂ p)
    (htrace : apTrace W₂ p = apTrace W₁ p) (hne : apTrace W₁ p ≠ 0)
    (hN₁ : ¬ p ∣ N₁) (hN₂ : ¬ p ∣ N₂)
    {f₁ : FrickeForms.S2 N₁} {f₂ : FrickeForms.S2 N₂} {w₁ w₂ : ℂ}
    (hw₁ : FrickeInterpolation.Sign w₁) (hw₂ : FrickeInterpolation.Sign w₂)
    (hf₁ : FrickeForms.Fricke f₁ w₁) (hf₂ : FrickeForms.Fricke f₂ w₂)
    (hm₁ : ∀ j : ℕ, j ≠ 0 →
      PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f₁) = (W₁.LFunction j : ℂ))
    (hm₂ : ∀ j : ℕ, j ≠ 0 →
      PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f₂) = (W₂.LFunction j : ℂ))
    (η₁ η₂ : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p])
    {d₁ d₂ : ℂ_[p]} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    {b₁ b₂ : ∀ n : ℕ, ZMod (p ^ n) → ℤ_[p]}
    (hb₁ : ∀ n (x : ZMod (p ^ n)),
      SignedReciprocity.includeZ p (b₁ n x) = d₁ * ι (WeierstrassSigned.symbols W₁ N₁ w₁ η₁ n x))
    (hb₂ : ∀ n (x : ZMod (p ^ n)),
      SignedReciprocity.includeZ p (b₂ n x) = d₂ * ι (WeierstrassSigned.symbols W₂ N₂ w₂ η₂ n x)) :
    ∃ (V₁ V₂ : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧),
      (SignedReciprocity.Interpolates p (apTrace W₁ p : ℤ_[p])
          (fun i ↦ HeckeTrace.groupElement (b₁ i)) V₁ ∧
        ∀ U₁, SignedReciprocity.Interpolates p (apTrace W₁ p : ℤ_[p])
          (fun i ↦ HeckeTrace.groupElement (b₁ i)) U₁ → U₁ = V₁) ∧
      (SignedReciprocity.Interpolates p (apTrace W₁ p : ℤ_[p])
          (fun i ↦ HeckeTrace.groupElement (b₂ i)) V₂ ∧
        ∀ U₂, SignedReciprocity.Interpolates p (apTrace W₁ p : ℤ_[p])
          (fun i ↦ HeckeTrace.groupElement (b₂ i)) U₂ → U₂ = V₂) ∧
      (∀ (α β : ℂ_[p]), α + β = (apTrace W₁ p : ℂ_[p]) → α * β = (p : ℂ_[p]) → α ≠ β →
        (SignedReciprocity.Interpolates p (apTrace W₁ p : ℤ_[p])
            (fun i ↦ HeckeTrace.groupElement (b₁ i)) V₁ ↔
          ∀ (n : ℕ) (z : ℂ_[p]) (hz : IsPrimitiveRoot z (p ^ (n + 1))),
            let hs := SignedReciprocity.root_small hz.pow_eq_one
            ![SignedReciprocity.value z V₁.1, SignedReciprocity.value z V₁.2] ᵥ*
                (sprungLogMatrix ℂ_[p] p (apTrace W₁ p) (Fact.out : p.Prime)
                  (padicComplex_norm_p p) hss₁.2 α β).map (evalDiscHom hs) =
              ![(α⁻¹) ^ (n + 1 + sprungCExp p) *
                  SignedReciprocity.value z (HeckeTrace.groupElement (b₁ (n + 1))),
                (β⁻¹) ^ (n + 1 + sprungCExp p) *
                  SignedReciprocity.value z (HeckeTrace.groupElement (b₁ (n + 1)))])) ∧
      V₁.1 ≠ 0 ∧ V₁.2 ≠ 0 ∧ V₂.1 ≠ 0 ∧ V₂.2 ≠ 0 ∧
      V₁.1 * V₂.2 + V₁.2 * V₂.1 ≠ 0 ∧
      ∃ r s : ℕ,
        (∀ i < r, PowerSeries.coeff i V₁.1 = 0 ∧ PowerSeries.coeff i V₁.2 = 0) ∧
        (PowerSeries.coeff r V₁.1 ≠ 0 ∨ PowerSeries.coeff r V₁.2 ≠ 0) ∧
        (∀ j < s, PowerSeries.coeff j V₂.1 = 0 ∧ PowerSeries.coeff j V₂.2 = 0) ∧
        (PowerSeries.coeff s V₂.1 ≠ 0 ∨ PowerSeries.coeff s V₂.2 ≠ 0) ∧
        ((r + s : ℕ) : ℕ∞) ≤ (V₁.1 * V₂.2 + V₁.2 * V₂.1).order ∧
        (V₁.1 * V₂.2 + V₁.2 * V₂.1).order ≤ ((r + s + 1 : ℕ) : ℕ∞) := by
  obtain ⟨V₁, V₂, hI₁, hI₂, hV₁_1, hV₁_2, hV₂_1, hV₂_2, hdet, hord⟩ :=
    WeierstrassSigned.two_curve_mixed_sign_det hss₁ hss₂ htrace hne hN₁ hN₂ hw₁ hw₂ hf₁ hf₂
      hm₁ hm₂ η₁ η₂ ι hd₁ hd₂ hb₁ hb₂
  refine ⟨V₁, V₂, hI₁, hI₂, ?_, hV₁_1, hV₁_2, hV₂_1, hV₂_2, hdet, hord⟩
  intro α β hsum hprod hdiff
  exact rigid_sprungLogMatrix_interpolation_iff hss₁.2 hsum hprod hdiff

/-- **Headline Theorem 3 (Unconditional Reciprocal-Queue Nonvanishing, `GL₂(ℂ_[p])`-Invariant Cubic
Independence `≤ r + 3`, Hensel Sharpness of Both `+1` and `+3`, Two-Row Mixed-Sign Determinants,
and `0-sorry` Elliptic & Queue Satisfiability Witnesses)**:
1. For every prime `p`, every nonzero `a ∈ p ℤ_[p]`, and every nonzero reciprocal queue `P` with
   `FE p u P`, its unique `ℤ_[p]⟦X⟧²` interpolant `w` satisfies `w.1 ≠ 0`, `w.2 ≠ 0`,
   `|ord_X(w.1) - ord_X(w.2)| ≤ 1`, and `ord_X(c₁ w.1 + c₂ w.2) ≤ r + 3`, and both the `+1`
   order-gap bound and the `+3` cubic bound are sharp;
2. At `p ∈ {2, 3}`, any two nonzero reciprocal queues `PW, PZ` (`FE p uw PW`, `FE p uz PZ`) satisfy
   `W.1 * Z.2 + W.2 * Z.1 ≠ 0` with vanishing order in `{r + s, r + s + 1}`;
3. `curve5077a1` (`[curve5077a1.IsElliptic]`) and `curve17747` (`[curve17747.IsElliptic]`)
   unconditionally realize all four nonzero supersingular regimes `(2, -2)`, `(2, +2)`, `(3, -3)`,
   `(3, +3)`, and explicit reciprocal queues inhabit `(2, -2)` and `(3, -3)`. -/
theorem headline_reciprocal_queue_sharp_bounds_and_witnesses :
    (∀ {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (_ha : (p : ℤ_[p]) ∣ a) (_ha' : a ≠ 0),
      (∀ {P : ℕ → ℤ_[p]⟦X⟧} {u : ℤ_[p]⟦X⟧} {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧},
        SignedReciprocity.Queue p a P → SignedReciprocity.FE p u P →
        (∃ n, ¬ SignedReciprocity.omega p n ∣ P n) →
        SignedReciprocity.Interpolates p a P w →
        w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1.order ≤ w.2.order + 1 ∧ w.2.order ≤ w.1.order + 1 ∧
        ∃ r : ℕ, SignedReciprocity.Cubic.RankTwo w r ∧
          ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
            (C c₁ * PowerSeries.map (SignedReciprocity.includeZ p) w.1 +
              C c₂ * PowerSeries.map (SignedReciprocity.includeZ p) w.2).order ≤ ↑(r + 3)) ∧
      (∃ (P : ℕ → ℤ_[p]⟦X⟧) (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧),
        SignedReciprocity.Queue p a P ∧ SignedReciprocity.FE p 1 P ∧
        (¬ SignedReciprocity.omega p 0 ∣ P 0) ∧ SignedReciprocity.Interpolates p a P w ∧
        w.1.order = 1 ∧ w.2.order = 0) ∧
      (∃ (Q : ℕ → ℤ_[p]⟦X⟧) (v : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) (y : ℤ_[p]),
        SignedReciprocity.Queue p a Q ∧ SignedReciprocity.FE p 1 Q ∧
        (¬ SignedReciprocity.omega p 1 ∣ Q 1) ∧ SignedReciprocity.Interpolates p a Q v ∧
        v.1.order = 0 ∧ (v.2 - C y * v.1).order = 3)) ∧
    (∀ {p : ℕ} [Fact p.Prime], (p = 2 ∨ p = 3) →
      ∀ {a : ℤ_[p]}, (p : ℤ_[p]) ∣ a → a ≠ 0 →
      ∀ {PW PZ : ℕ → ℤ_[p]⟦X⟧} {uw uz : ℤ_[p]⟦X⟧} {W Z : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧},
        SignedReciprocity.Queue p a PW → SignedReciprocity.Queue p a PZ →
        SignedReciprocity.FE p uw PW → SignedReciprocity.FE p uz PZ →
        (∃ n, ¬ SignedReciprocity.omega p n ∣ PW n) →
        (∃ n, ¬ SignedReciprocity.omega p n ∣ PZ n) →
        SignedReciprocity.Interpolates p a PW W →
        SignedReciprocity.Interpolates p a PZ Z →
        W.1 * Z.2 + W.2 * Z.1 ≠ 0) ∧
    (curve5077a1.IsElliptic ∧ curve17747.IsElliptic ∧
      (letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
       HasGoodSupersingularReductionAt curve5077a1 2 ∧ apTrace curve5077a1 2 = -2 ∧
       HasGoodSupersingularReductionAt curve17747 2 ∧ apTrace curve17747 2 = 2) ∧
      (letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
       HasGoodSupersingularReductionAt curve5077a1 3 ∧ apTrace curve5077a1 3 = -3 ∧
       HasGoodSupersingularReductionAt curve17747 3 ∧ apTrace curve17747 3 = 3)) ∧
    (letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
     ∃ (P : ℕ → ℤ_[2]⟦X⟧) (w : ℤ_[2]⟦X⟧ × ℤ_[2]⟦X⟧),
       SignedReciprocity.Queue 2 (-2 : ℤ_[2]) P ∧ SignedReciprocity.FE 2 1 P ∧
       (¬ SignedReciprocity.omega 2 0 ∣ P 0) ∧
       SignedReciprocity.Interpolates 2 (-2 : ℤ_[2]) P w ∧
       w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1 * w.2 + w.2 * w.1 ≠ 0) ∧
    (letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     ∃ (P : ℕ → ℤ_[3]⟦X⟧) (w : ℤ_[3]⟦X⟧ × ℤ_[3]⟦X⟧),
       SignedReciprocity.Queue 3 (-3 : ℤ_[3]) P ∧ SignedReciprocity.FE 3 1 P ∧
       (¬ SignedReciprocity.omega 3 0 ∣ P 0) ∧
       SignedReciprocity.Interpolates 3 (-3 : ℤ_[3]) P w ∧
       w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1 * w.2 + w.2 * w.1 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p _ a ha ha'
    refine ⟨?_, SignedReciprocity.interpolant_sharp ha ha',
      SignedReciprocity.Cubic.sharp ha ha'⟩
    intro P u w hQ hFE hnonvan hI
    obtain ⟨hw1, hw2, ho1, ho2⟩ := SignedReciprocity.interpolant_nonzero ha ha' hQ hFE hnonvan hI
    obtain ⟨r, hr, hcub⟩ := SignedReciprocity.Cubic.independent ha ha' hQ hFE hnonvan hI
    exact ⟨hw1, hw2, ho1, ho2, r, hr, hcub⟩
  · intro p _ hp23 a ha ha' PW PZ uw uz W Z hQW hQZ hFEW hFEZ hnW hnZ hIW hIZ
    exact (SignedReciprocity.TwoRowMixedSign.interpolant_mixed_sign_det_nonzero
      hp23 ha ha' hQW hQZ hFEW hFEZ hnW hnZ hIW hIZ).1
  · exact ⟨inferInstance, inferInstance,
      ⟨curve5077a1_good_supersingular_two.1, curve5077a1_good_supersingular_two.2,
       curve17747_good_supersingular_two.1, curve17747_good_supersingular_two.2⟩,
      ⟨curve5077a1_good_supersingular_three.1, curve5077a1_good_supersingular_three.2,
       curve17747_good_supersingular_three.1, curve17747_good_supersingular_three.2⟩⟩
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

end TruthMines.SprungChromaticConjectures
end
