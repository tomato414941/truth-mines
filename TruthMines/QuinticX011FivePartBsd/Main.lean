module

public import TruthMines.QuinticX011FivePartBsd.Defs
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# `5`-Part Strong BSD of the `11a` Isogeny Class Over Cyclic Quintic Fields at the Eisenstein Prime `5`

Headline theorems for `TruthMines.QuinticX011FivePartBsd` across the non-CM prime-conductor `11a`
`5`-isogeny class $\{X_0(11) = \text{curve11a1},\; \text{curve11a2},\; X_1(11) = \text{curve11a3}\}$
over cyclic quintic fields $K_\ell = \text{CyclicQuinticField }\ell \subset \mathbb{Q}(\zeta_\ell)^+$
($\ell \equiv 1 \pmod 5$ prime, $\ell \ne 11$):

1. **`cyclicQuintic_genus_torsion_and_tamagawa_invariants`**:
   Unconditional degree $[K_\ell : \mathbb{Q}] = 5$, Galois and totally real structure
   ($r_1 = 5, r_2 = 0$), discriminant $\Delta_{K_\ell} = \ell^4$, genus-theory class-number
   non-divisibility $5 \nmid h(K_\ell)$, global minimal Weierstrass models over $\mathcal{O}_{K_\ell}$,
   exact torsion orders $(5, 1, 5)$, and exact global Tamagawa products $(3125 \text{ or } 5,\; 1,\; 1)$.
2. **`quintic_twist_eisenstein_mod_one_sub_zeta5_and_cup_product_square`**:
   Universal Birch–Stevens integrality $\mathcal{L}(X_1(11), \chi) = \alpha_\chi \in \mathbb{Z}[\zeta_5]$
   with $\mathcal{L}(X_0(11), \chi) = 5\alpha_\chi$ and $\mathcal{L}(11a2, \chi) = 25\alpha_\chi$,
   universal mod-$(1 - \zeta_5)$ congruence
   $\alpha_\chi \equiv -\#X_0(11)(\mathbb{F}_\ell)/25 + \frac{\ell - 1}{5}\log_{11}(\ell) \pmod{1 - \zeta_5}$,
   and split-$11$ cup-product square law $\alpha_\chi \equiv (\log_{11}(\ell))^2 \pmod{1 - \zeta_5}$.
3. **`inertEleven_rank_zero_and_order_625_five_torsion_sha`**:
   Infinitely many inert-$11$ primes $\ell \equiv 1 \pmod 5$ ($\ell \ne 11$,
   $11^{(\ell-1)/5} \not\equiv 1 \pmod \ell$), and for every such $\ell$, unconditional Mordell–Weil
   rank $0$ across all three curves over $K_\ell$ together with an unconditional order-$625$ subgroup
   $(\mathbb{Z}/5\mathbb{Z})^4 \hookrightarrow \mathrm{Ш}(X_0(11) / K_\ell)[5^\infty]$.
4. **`splitEleven_infinite_family_weak_and_five_part_strong_bsd`**:
   Unconditional infinitude of split-$11$ primes $\ell \equiv 1 \pmod 5$ with
   $\log_{11}(\ell) \ne 0$ ($\ell \not\equiv \pm 1 \pmod{11}$), and for every such $\ell$,
   explicit Mordell–Weil rank $0$, `NumberFieldWeakBsdFor`, and `NumberFieldStrongBsdAtPrimeFor · 5`
   across all three curves `curve11a1`, `curve11a2`, and `curve11a3` over $K_\ell$, with exact
   `5`-primary Tate–Shafarevich cardinalities
   $(\#\mathrm{Ш}(11a1/K_\ell)[5^\infty],\; \#\mathrm{Ш}(11a2/K_\ell)[5^\infty],\;
     \#\mathrm{Ш}(11a3/K_\ell)[5^\infty]) = (1,\; 390625,\; 1)$ ($390625 = 5^8$).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Polynomial NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators Matrix Topology ZMod

namespace TruthMines.QuinticX011FivePartBsd

/-- **Theorem 1 (Unconditional Genus Theory, Global Minimality, Exact `(5, 1, 5)` Torsion, and
Exact `(3125 or 5, 1, 1)` Global Tamagawa Invariants Over Every Cyclic Quintic Field `K_ℓ`)**:
For every prime `ℓ` with `ℓ ≡ 1 (mod 5)` and `ℓ ≠ 11` (hence `ℓ ≥ 31`):
1. `CyclicQuinticField ℓ` is a Galois, totally real cyclic quintic extension of `ℚ` of degree `5`,
   signature `(5, 0)`, discriminant `ℓ^4`, and class number coprime to `5` (`¬ 5 ∣ classNumber K_ℓ`);
2. `curve11a1`, `curve11a2`, and `curve11a3` remain global minimal Weierstrass models over `𝓞 K_ℓ`;
3. Their `K_ℓ`-rational torsion subgroups are finite of exact orders `(5, 1, 5)`; and
4. Their global Tamagawa products over `K_ℓ` equal `(if ElevenSplitsInQuintic ℓ then 3125 else 5, 1, 1)`. -/
theorem cyclicQuintic_genus_torsion_and_tamagawa_invariants
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) (hℓ11 : ℓ ≠ 11) :
    letI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    letI := Classical.dec (ElevenSplitsInQuintic ℓ)
    Module.finrank ℚ (CyclicQuinticField ℓ) = 5 ∧
      IsGalois ℚ (CyclicQuinticField ℓ) ∧
      NumberField.IsTotallyReal (CyclicQuinticField ℓ) ∧
      InfinitePlace.nrRealPlaces (CyclicQuinticField ℓ) = 5 ∧
      InfinitePlace.nrComplexPlaces (CyclicQuinticField ℓ) = 0 ∧
      NumberField.discr (CyclicQuinticField ℓ) = (ℓ : ℤ) ^ 4 ∧
      ¬ (5 ∣ NumberField.classNumber (CyclicQuinticField ℓ)) ∧
      IsNumberFieldGlobalMinimalModel (curve11a1.baseChange (CyclicQuinticField ℓ)) ∧
      IsNumberFieldGlobalMinimalModel (curve11a2.baseChange (CyclicQuinticField ℓ)) ∧
      IsNumberFieldGlobalMinimalModel (curve11a3.baseChange (CyclicQuinticField ℓ)) ∧
      Finite (numberFieldTorsionSubgroup (curve11a1.baseChange (CyclicQuinticField ℓ))) ∧
      Finite (numberFieldTorsionSubgroup (curve11a2.baseChange (CyclicQuinticField ℓ))) ∧
      Finite (numberFieldTorsionSubgroup (curve11a3.baseChange (CyclicQuinticField ℓ))) ∧
      numberFieldTorsionCard (curve11a1.baseChange (CyclicQuinticField ℓ)) = 5 ∧
      numberFieldTorsionCard (curve11a2.baseChange (CyclicQuinticField ℓ)) = 1 ∧
      numberFieldTorsionCard (curve11a3.baseChange (CyclicQuinticField ℓ)) = 5 ∧
      numberFieldGlobalTamagawa (curve11a1.baseChange (CyclicQuinticField ℓ)) =
        (if ElevenSplitsInQuintic ℓ then 3125 else 5) ∧
      numberFieldGlobalTamagawa (curve11a2.baseChange (CyclicQuinticField ℓ)) = 1 ∧
      numberFieldGlobalTamagawa (curve11a3.baseChange (CyclicQuinticField ℓ)) = 1 := by
  sorry

/-- **Theorem 2 (Universal Mod-`(1 - ζ_5)` Quintic-Twist `L`-Value Congruence and Split-`11`
Cup-Product Square Law)**:
For every prime `ℓ` with `ℓ ≡ 1 (mod 5)` and `ℓ ≠ 11`, and every nontrivial order-`5` Dirichlet
character `χ : DirichletCharacter ℂ ℓ` (`χ ≠ 1`, `χ ^ 5 = 1`):
1. `curve11a1`, `curve11a2`, and `curve11a3` admit entire Dirichlet-twisted Hasse–Weil `L`-functions
   `L₁, L₂, L₃ : ℂ → ℂ` and an algebraic integer `α_χ ∈ 𝓞 ℚ(ζ_5)` satisfying
   `𝓛(X₁(11), χ) = α_χ`, `𝓛(X₀(11), χ) = 5 α_χ`, and `𝓛(11a2, χ) = 25 α_χ`;
2. `25 ∣ #X₀(11)(𝔽_ℓ)` and
   `α_χ ≡ -(#X₀(11)(𝔽_ℓ) / 25) + ((ℓ - 1) / 5) · log_{11}(ℓ) (mod 1 - ζ_5)`;
3. Whenever `ElevenSplitsInQuintic ℓ` holds,
   `α_χ ≡ (log_{11}(ℓ))² (mod 1 - ζ_5)`, so `(1 - ζ_5) ∣ α_χ ↔ modElevenLog5 ℓ = 0`. -/
theorem quintic_twist_eisenstein_mod_one_sub_zeta5_and_cup_product_square
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) (hℓ11 : ℓ ≠ 11)
    (χ : DirichletCharacter ℂ ℓ) (hχ_ne : χ ≠ 1) (hχ_pow : χ ^ 5 = 1) :
    letI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    25 ∣ Nat.card (intCurve11a1.baseChange (ZMod ℓ)).toAffine.Point ∧
      ∃ (L₁ L₂ L₃ : ℂ → ℂ) (α_χ : 𝓞 CyclotomicFiveSubfield),
        HasEntireDirichletTwistedL curve11a1 χ L₁ ∧
          HasEntireDirichletTwistedL curve11a2 χ L₂ ∧
          HasEntireDirichletTwistedL curve11a3 χ L₃ ∧
          birchStevensAlgLValue curve11a3 χ L₃ = ((α_χ : CyclotomicFiveSubfield) : ℂ) ∧
          birchStevensAlgLValue curve11a1 χ L₁ = 5 * ((α_χ : CyclotomicFiveSubfield) : ℂ) ∧
          birchStevensAlgLValue curve11a2 χ L₂ = 25 * ((α_χ : CyclotomicFiveSubfield) : ℂ) ∧
          α_χ - (((-((Nat.card (intCurve11a1.baseChange (ZMod ℓ)).toAffine.Point / 25 : ℕ) : ℤ) +
              (((ℓ - 1) / 5 : ℕ) : ℤ) * ((modElevenLog5 ℓ).val : ℤ)) : ℤ) :
            𝓞 CyclotomicFiveSubfield) ∈ primeOneSubZeta5 ∧
          (ElevenSplitsInQuintic ℓ →
            α_χ - ((((modElevenLog5 ℓ).val ^ 2 : ℕ) : ℤ) : 𝓞 CyclotomicFiveSubfield) ∈
              primeOneSubZeta5 ∧
            (α_χ ∈ primeOneSubZeta5 ↔ modElevenLog5 ℓ = 0)) := by
  sorry

/-- **Theorem 3 (Inert-`11` Infinite Family: Unconditional Mordell–Weil Rank Zero and Order-`625`
`5`-Torsion Subgroup in `Ш(X₀(11) / K_ℓ)`)**:
There are infinitely many primes `ℓ ≡ 1 (mod 5)` (`ℓ ≠ 11`) for which `11` is inert in `K_ℓ`
(`¬ ElevenSplitsInQuintic ℓ`), and for every such prime `ℓ`:
1. Every `K_ℓ`-rational point on `curve11a1`, `curve11a2`, and `curve11a3` is torsion (`rk_ℤ = 0`);
2. `Ш(X₀(11) / K_ℓ)[5^∞]` contains an unconditional subgroup isomorphic to `(ℤ/5ℤ)⁴` of order
   `625 = 5⁴`. -/
theorem inertEleven_rank_zero_and_order_625_five_torsion_sha :
    {ℓ : ℕ | ℓ.Prime ∧ ℓ % 5 = 1 ∧ ℓ ≠ 11 ∧ ¬ ElevenSplitsInQuintic ℓ}.Infinite ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ % 5 = 1 → ℓ ≠ 11 → ¬ ElevenSplitsInQuintic ℓ →
        letI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
        (∀ P : (curve11a1.baseChange (CyclicQuinticField ℓ)).toAffine.Point, IsOfFinAddOrder P) ∧
          (∀ P : (curve11a2.baseChange (CyclicQuinticField ℓ)).toAffine.Point, IsOfFinAddOrder P) ∧
          (∀ P : (curve11a3.baseChange (CyclicQuinticField ℓ)).toAffine.Point, IsOfFinAddOrder P) ∧
          ∃ ι_sha : (Fin 4 → ZMod 5) →+
              numberFieldShaPrimary (curve11a1.baseChange (CyclicQuinticField ℓ)) 5,
            Function.Injective ι_sha := by
  sorry

/-- **Theorem 4 (Split-`11` Infinite Family: Unconditional Rank-Zero Weak BSD, `5`-Part Strong BSD,
and Exact `(1, 5^8, 1)` `5`-Primary Tate–Shafarevich Groups Across the Full `11a` Isogeny Class)**:
There are infinitely many primes `ℓ ≡ 1 (mod 5)` such that `ElevenSplitsInQuintic ℓ` and
`modElevenLog5 ℓ ≠ 0` (`ℓ ≢ ±1 (mod 11)`), and for every such prime `ℓ` (automatically `ℓ ≠ 11`):
1. Every `K_ℓ`-rational point on `curve11a1`, `curve11a2`, and `curve11a3` is torsion (`rk_ℤ = 0`);
2. `curve11a1`, `curve11a2`, and `curve11a3` base-changed to `CyclicQuinticField ℓ` unconditionally
   satisfy `NumberFieldWeakBsdFor` and `NumberFieldStrongBsdAtPrimeFor · 5`; and
3. Their `5`-primary Tate–Shafarevich groups over `CyclicQuinticField ℓ` are finite of exact orders
   `(#Ш(11a1 / K_ℓ)[5^∞], #Ш(11a2 / K_ℓ)[5^∞], #Ш(11a3 / K_ℓ)[5^∞]) = (1, 390625, 1)`, with
   `Ш(11a2 / K_ℓ)[5^∞] ≃+ (ℤ/5ℤ)⁸` (`390625 = 5⁸`). -/
theorem splitEleven_infinite_family_weak_and_five_part_strong_bsd :
    {ℓ : ℕ | ℓ.Prime ∧ ℓ % 5 = 1 ∧ ElevenSplitsInQuintic ℓ ∧ modElevenLog5 ℓ ≠ 0}.Infinite ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ % 5 = 1 → ElevenSplitsInQuintic ℓ → modElevenLog5 ℓ ≠ 0 →
        letI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
        letI : Fact (Nat.Prime 5) := ⟨by decide⟩
        letI : DecidableEq (CyclicQuinticField ℓ) := Classical.decEq _
        (∀ P : (curve11a1.baseChange (CyclicQuinticField ℓ)).toAffine.Point, IsOfFinAddOrder P) ∧
          (∀ P : (curve11a2.baseChange (CyclicQuinticField ℓ)).toAffine.Point, IsOfFinAddOrder P) ∧
          (∀ P : (curve11a3.baseChange (CyclicQuinticField ℓ)).toAffine.Point, IsOfFinAddOrder P) ∧
          NumberFieldWeakBsdFor (curve11a1.baseChange (CyclicQuinticField ℓ)) ∧
          NumberFieldWeakBsdFor (curve11a2.baseChange (CyclicQuinticField ℓ)) ∧
          NumberFieldWeakBsdFor (curve11a3.baseChange (CyclicQuinticField ℓ)) ∧
          NumberFieldStrongBsdAtPrimeFor (curve11a1.baseChange (CyclicQuinticField ℓ)) 5 ∧
          NumberFieldStrongBsdAtPrimeFor (curve11a2.baseChange (CyclicQuinticField ℓ)) 5 ∧
          NumberFieldStrongBsdAtPrimeFor (curve11a3.baseChange (CyclicQuinticField ℓ)) 5 ∧
          Finite (numberFieldShaPrimary (curve11a1.baseChange (CyclicQuinticField ℓ)) 5) ∧
          Finite (numberFieldShaPrimary (curve11a2.baseChange (CyclicQuinticField ℓ)) 5) ∧
          Finite (numberFieldShaPrimary (curve11a3.baseChange (CyclicQuinticField ℓ)) 5) ∧
          Nat.card (numberFieldShaPrimary (curve11a1.baseChange (CyclicQuinticField ℓ)) 5) = 1 ∧
          Nat.card (numberFieldShaPrimary (curve11a2.baseChange (CyclicQuinticField ℓ)) 5) = 390625 ∧
          Nat.card (numberFieldShaPrimary (curve11a3.baseChange (CyclicQuinticField ℓ)) 5) = 1 ∧
          Nonempty (numberFieldShaPrimary (curve11a2.baseChange (CyclicQuinticField ℓ)) 5 ≃+
            (Fin 8 → ZMod 5)) := by
  sorry

end TruthMines.QuinticX011FivePartBsd

end
