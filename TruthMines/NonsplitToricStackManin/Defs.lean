module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TruthMines.AnisotropicToricMPoints.Defs

/-!
# The Darda–Yasuda Stacky Batyrev–Manin Conjecture for Non-Split Anisotropic Toric Deligne–Mumford Stacks and Canonical-Quotient Fano Toric Varieties

Let `E / K` be a finite Galois extension of number fields with Galois group `G = Gal(E/K)`, `T` a
`K`-anisotropic algebraic torus split by `E` with character lattice `M = X^*(T_E)` (`M^G = {0}`),
cocharacter lattice `N_rig = Hom_ℤ(M, ℤ)`, and `𝚺 = (N_rig, Σ, (b_i, β_tor(i))_{i ∈ R})` a complete
`G`-equivariant simplicial stacky fan (Borisov–Chen–Smith, *J. Amer. Math. Soc.* **18** (2005),
193–215; Fantechi–Mann–Nironi, *J. Reine Angew. Math.* **648** (2010), 201–244; Huruguen, *J.
Algebra* **340** (2011), 245–270) equipped with a finite diagonalizable generic stabilizer group
scheme `𝒢 = ∏_{j ∈ J_stab} 𝛍_{ℓ_j, K}` (`ℓ_j ≥ 1`). Over `E`, `(𝚺, 𝒢)` defines a smooth proper
tame toric Deligne–Mumford stack `𝒳_E` with open dense stacky torus
`𝒯_E ≅ T_E ×_E ∏_{j ∈ J_stab} B𝛍_{ℓ_j, E}`; whenever every cone-orbit subfan `G · σ` of the coarse
simplicial fan `Σ` is quasi-projective (in particular whenever the coarse toric variety `X_{Σ, E}`
is projective, e.g., in the Fano/ample case), `𝒳_E` descends effectively to a non-split toric
Deligne–Mumford stack `𝒳` over `K` with open stacky torus
`𝒯(K) ≅ T(K) × ∏_{j ∈ J_stab} Kˣ / (Kˣ)^{ℓ_j}` (Hilbert's Theorem 90).

In *The Batyrev–Manin conjecture for DM stacks* (*J. Eur. Math. Soc.* **28** (2026), 2351–2400,
Conjectures 5.6, 7.6, & 9.10; cf. Ellenberg–Satriano–Zureick-Brown, *Forum Math. Sigma* **11**
(2023), e14, Conjecture 4.14) and *The Manin conjecture for toric stacks* (`arXiv:2311.02012`,
Nov 2023), Ratko Darda and Takehiko Yasuda introduced raised line bundles `(L, c)` and stacky
heights `H_{(L, c)}` incorporating non-archimedean twisted-sector contributions from the rigidified
cyclotomic inertia stack `𝒥_0 𝒳`, whose geometric connected components `π_0(𝒥_0 𝒳_E)` are indexed
by the finite box set `Box(𝚺, ℓ) = Box_rig(𝚺) × ∏_{j ∈ J_stab} (ℤ / ℓ_j ℤ)` (where each `B𝛍_{ℓ_j}`
has `π_0(𝒥_0 B𝛍_{ℓ_j, K}) ≅ ℤ / ℓ_j ℤ` with trivial `Gal(K̄/K)`-action and `age ≡ 0`, in contrast
to constant-group gerbes `B(ℤ / ℓ_j ℤ)`; Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Example
2.15, p. 2359). For any nef anticanonical divisor `ω_𝒳⁻¹ = ∑_{i ∈ R} E_i` and any `G`-invariant
**adequate** raising function `c : Box(𝚺, ℓ) → ℝ` (`c(0, 0) = 0` and `age(Y) + c(Y) ≥ 1` on
`Box*(𝚺, ℓ) = Box(𝚺, ℓ) \ {(0, 0)}`), Conjecture 5.6 predicts Fujita invariant `a = 1` and
logarithmic Manin exponent
`b(K, 𝒳, (ω_𝒳⁻¹, c)) = ρ(𝒳) + j_c(𝒳)`,
where `ρ(𝒳) = rank Pic(𝒳) = #(R / G)` and
`j_c(𝒳) = #{O ∈ Box*(𝚺, ℓ) / G : age(O) + c(O) = 1}`.

Previously:
* Darda and Yasuda (`arXiv:2311.02012`, Theorem 1.3.1 / Corollary 4.4.5) proved the conjecture
  only for **split** toric stacks (`T = 𝔾_m^d`) and only for the specific orbifold anticanonical
  raising function `c = 1 - age`, explicitly posing the extensions to **non-split toric stacks**
  and **general raised line bundles** as open problems (`arXiv:2311.02012`, §1.3, p. 3).
* Nicolas Bongiorno (`arXiv:2510.22325v3`, June 2026, p. 2; `arXiv:2603.13938`, March 2026)
  likewise noted that the non-split toric stack case remained open.
* Specializing to `J_stab = ∅` and `c ≡ 0` on a canonical stacky fan (`IsCanonicalStackyFan`,
  primitive ray generators `b_i ∈ N_rig` and `age(y) ≥ 1` for all `y ∈ Box_rig*(𝚺)`) models the
  crepant canonical orbifold stack `𝒳_can → X_Σ` over a singular `K`-anisotropic Fano or weak-Fano
  toric variety `X_Σ` with canonical quotient singularities—matching **Yasuda's Conjecture 7.6**
  (*J. Eur. Math. Soc.* **28** (2026), p. 2376) with `b = rank Pic(X_Σ) + δ(K, X_Σ)` and zero
  dependence on any finite set of places `S`. Note that in this `c ≡ 0`, `J_stab = ∅` coarse-moduli
  specialization, pulling back `-K_{X_Σ}` along a `G`-equivariant smooth toric resolution
  `π : X̃_{Σ̃} → X_Σ` already yields the **leading-order `(1 + o(1))` asymptotic** on `T(K)` from
  Batyrev–Tschinkel's general line-bundle theorem on smooth toric varieties (*Duke Math. J.* **79**
  (1995), 59–106, Theorems 4.3.2–4.3.3; *J. Algebraic Geom.* **7** (1998), 15–53; cf. Darda–Yasuda,
  *J. Eur. Math. Soc.* **28** (2026), Example 7.9); our corollary gives a direct resolution-free
  stacky proof directly on the singular fan `Σ` via `Box_rig(𝚺)` and upgrades the `(1 + o(1))`
  leading asymptotic to a full log-polynomial main term `B P(log B)` with power-saving remainder
  `O(B^{1 - δ})`. By contrast, whenever `c ≢ 0` (such as `K_{𝒳, orb}⁻¹` with `c = 1 - age`) or
  `J_stab ≠ ∅` (generic stabilizer gerbes `B𝒢`), the non-archimedean twisted-sector weights and
  Kummer gerbe classes `Kˣ / (Kˣ)^{ℓ_j}` cannot be pulled back to any line-bundle height on a
  variety resolution, and the leading asymptotic itself is new.

This package establishes unconditional power-saving log-polynomial asymptotics on the open stacky
torus `𝒯(K)` (corresponding to the thin boundary complement `Z = (𝒳 \ 𝒯)(K)` and leaving
Darda–Yasuda's §5.4 Peyre-type stacky Tamagawa constant formula outside scope, asserting an
existential strictly positive leading coefficient `P.leadingCoeff > 0` and power-saving exponent
`δ > 0`) across all non-split `K`-anisotropic complete simplicial stacky fans with nef `ω_𝒳⁻¹` and
all adequate `G`-invariant real raising functions `c`, together with the orbifold pseudo-effective
cone `(a, b)`-identification theorem (Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Conjecture
9.10; `arXiv:2508.20434v2`, Theorem 1.1) and an explicit `3`-dimensional non-split projective
canonical Fano witness over `E = ℚ(ζ_5)` exhibiting the strict four-way logarithmic exponent
hierarchy `1 = rank Pic(X_Σ) < 2 = b_Yasuda(X_Σ) < 4 = b_DY(𝒳_rig) < 8 = b_DY(𝒳_rig × B𝛍_2)`.
-/

open Filter Finset Topology
open scoped Classical BigOperators NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.AnisotropicToricMPoints

@[expose] public noncomputable section

namespace TruthMines.NonsplitToricStackManin
/-! ## 1. Galois-Equivariant Complete Simplicial Stacky Fans and Cone-Independent Coordinates -/

/-- A complete, `Gal(E/K)`-equivariant simplicial stacky fan `𝚺` on the character lattice
`M = X^*(T_E)` with finite ray index type `R = Σ(1)`, defining a smooth proper toric Deligne–Mumford
stack `𝒳_E` with rigidified torus `T_E` and a `Gal(E/K)`-semilinear action (Borisov–Chen–Smith,
*J. Amer. Math. Soc.* **18** (2005), §2–§3; Huruguen, *J. Algebra* **340** (2011), Theorem 1.22;
Darda–Yasuda, `arXiv:2311.02012`, §3.1). Stacky ray generators `b_i ∈ N_rig = Hom_ℤ(M, ℤ)` need not
be primitive (encoding root-stack ramification along boundary divisors whenever `b_i = r_i u_i` with
`r_i ≥ 2`), and each maximal cone `τ ∈ maxCones` has positive integer index `D_τ = coneIndex τ ≥ 1`
such that `D_τ · M ⊆ span_ℤ {m̃_{τ, i} : i ∈ τ}` with `⟨b_j, m̃_{τ, i}⟩ = D_τ δ_{i, j}`. -/
structure SimplicialStackyFan {K E : Type*} [Field K] [Field E] [Algebra K E]
    (M : Type*) [AddCommGroup M] (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M))
    (R : Type*) [Fintype R] [DecidableEq R] where
  /-- Left permutation action of `Gal(E/K)` on the ray set `R = Σ(1)`. -/
  rayAct : Gal(E/K) →* Equiv.Perm R
  /-- Free-part stacky ray generators `b_i ∈ N_rig = Hom_ℤ(M, ℤ)` (`i ∈ R`). -/
  stackyRayGen : R → (M →+ ℤ)
  /-- Maximal (`d`-dimensional) simplicial cones of `Σ`, represented by generating ray subsets. -/
  maxCones : Finset (Finset R)
  /-- Positive integer index `D_τ ≥ 1` clearing denominators of the dual `ℚ`-basis of `τ`. -/
  coneIndex : ∀ τ ∈ maxCones, ℕ
  /-- Scaled dual characters `m̃_{τ, i} ∈ M` satisfying `⟨b_j, m̃_{τ, i}⟩ = D_τ δ_{i, j}` on `τ`. -/
  scaledDualChar : ∀ τ ∈ maxCones, R → M
  /-- `Σ` possesses at least one maximal cone. -/
  nonempty_maxCones : maxCones.Nonempty
  /-- Every ray `i ∈ R` belongs to at least one maximal cone of `Σ`. -/
  ray_in_maxCone : ∀ i : R, ∃ τ ∈ maxCones, i ∈ τ
  /-- Positivity of every cone index `D_τ ≥ 1`. -/
  coneIndex_pos : ∀ {τ : Finset R} (hτ : τ ∈ maxCones), 1 ≤ coneIndex τ hτ
  /-- `Gal(E/K)`-equivariance of the stacky ray generators: `⟨b_{σ · i}, σ · m⟩ = ⟨b_i, m⟩`. -/
  stackyRayGen_equivariant : ∀ (σ : Gal(E/K)) (i : R) (m : M),
    stackyRayGen (rayAct σ i) (ρ σ m) = stackyRayGen i m
  /-- `Gal(E/K)`-invariance of the collection of maximal cones. -/
  maxCones_equivariant : ∀ (σ : Gal(E/K)) {τ : Finset R},
    τ ∈ maxCones → τ.map (rayAct σ).toEmbedding ∈ maxCones
  /-- Simplicial duality: `⟨b_j, m̃_{τ, i}⟩ = D_τ δ_{i, j}` for `i, j ∈ τ`. -/
  simplicial_dual_pairing : ∀ {τ : Finset R} (hτ : τ ∈ maxCones) {i j : R},
    i ∈ τ → j ∈ τ → stackyRayGen j (scaledDualChar τ hτ i) =
      if i = j then (coneIndex τ hτ : ℤ) else 0
  /-- Simplicial `ℚ`-basis expansion: `D_τ · m = ∑_{i ∈ τ} ⟨b_i, m⟩ · m̃_{τ, i}` for all `m ∈ M`. -/
  simplicial_span : ∀ {τ : Finset R} (hτ : τ ∈ maxCones) (m : M),
    (coneIndex τ hτ : ℤ) • m = ∑ i ∈ τ, (stackyRayGen i m) • scaledDualChar τ hτ i
  /-- Completeness of `Σ`: every `x ∈ N_{rig, ℝ}` belongs to `Cone(τ)` for some `τ ∈ maxCones`. -/
  fan_complete : ∀ x : M →+ ℝ,
    ∃ τ, ∃ hτ : τ ∈ maxCones, ∀ i ∈ τ, 0 ≤ x (scaledDualChar τ hτ i)
  /-- Simplicial cone-intersection property `Cone(τ₁) ∩ Cone(τ₂) = Cone(τ₁ ∩ τ₂)`: if `x` lies in
  both `Cone(τ₁)` and `Cone(τ₂)`, every ray of `τ₁` with strictly positive coordinate lies in `τ₂`. -/
  fan_cone_inter : ∀ (x : M →+ ℝ) {τ₁ τ₂ : Finset R}
    (hτ₁ : τ₁ ∈ maxCones) (hτ₂ : τ₂ ∈ maxCones),
    (∀ i ∈ τ₁, 0 ≤ x (scaledDualChar τ₁ hτ₁ i)) →
    (∀ j ∈ τ₂, 0 ≤ x (scaledDualChar τ₂ hτ₂ j)) →
    ∀ i ∈ τ₁, 0 < x (scaledDualChar τ₁ hτ₁ i) → i ∈ τ₂

/-- Left `Gal(E/K)`-action on `R = Σ(1)` induced by `𝚺.rayAct`. -/
@[instance_reducible]
def stackyRayMulAction {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : MulAction Gal(E/K) R where
  smul σ i := fan.rayAct σ i
  one_smul i := by
    change fan.rayAct 1 i = i
    rw [map_one]
    rfl
  mul_smul σ₁ σ₂ i := by
    change fan.rayAct (σ₁ * σ₂) i = fan.rayAct σ₁ (fan.rayAct σ₂ i)
    rw [map_mul]
    rfl

/-- Number of `Gal(E/K)`-orbits `#(R / G)` of stacky boundary rays (`ρ(𝒳)` when `T` is
`K`-anisotropic; Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), §5.2 & §9.2). -/
def stackyRayOrbitCount {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : ℕ :=
  letI : MulAction Gal(E/K) R := stackyRayMulAction fan
  Nat.card (Quotient (MulAction.orbitRel Gal(E/K) R))

/-- `Gal(E/K)`-invariant rational stacky boundary divisors `(ℚ^R)^G`. -/
def gInvariantStackyDiv {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : Submodule ℚ (R → ℚ) where
  carrier := {d : R → ℚ | ∀ (σ : Gal(E/K)) (i : R), d (fan.rayAct σ i) = d i}
  add_mem' {d₁ d₂} hd₁ hd₂ σ i := by simp [hd₁ σ i, hd₂ σ i]
  zero_mem' _ _ := rfl
  smul_mem' c {d} hd σ i := by simp [hd σ i]

/-- Subspace of `Gal(E/K)`-invariant principal rational stacky boundary divisors. -/
def gInvariantPrincipalStackyDiv {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : Submodule ℚ (gInvariantStackyDiv fan) where
  carrier := {d | ∃ (c : ℚ) (m : M), ∀ i : R, d.1 i = c * (fan.stackyRayGen i m : ℚ)}
  add_mem' := by
    rintro d₁ d₂ ⟨c₁, m₁, h₁⟩ ⟨c₂, m₂, h₂⟩
    by_cases hc : c₁ = 0 ∧ c₂ = 0
    · refine ⟨0, 0, fun i => ?_⟩
      change d₁.1 i + d₂.1 i = 0 * (fan.stackyRayGen i 0 : ℚ)
      rw [h₁ i, h₂ i, hc.1, hc.2]
      ring
    · obtain ⟨n₁, d_1, hd1_pos, eq1⟩ : ∃ (n : ℤ) (k : ℕ), 0 < k ∧ c₁ = (n : ℚ) / (k : ℚ) :=
        ⟨c₁.num, c₁.den, c₁.pos, (Rat.num_div_den c₁).symm⟩
      obtain ⟨n₂, d_2, hd2_pos, eq2⟩ : ∃ (n : ℤ) (k : ℕ), 0 < k ∧ c₂ = (n : ℚ) / (k : ℚ) :=
        ⟨c₂.num, c₂.den, c₂.pos, (Rat.num_div_den c₂).symm⟩
      refine ⟨1 / ((d_1 * d_2 : ℕ) : ℚ), (n₁ * (d_2 : ℤ)) • m₁ + (n₂ * (d_1 : ℤ)) • m₂, fun i => ?_⟩
      change d₁.1 i + d₂.1 i = _
      have hk1 : (d_1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
      have hk2 : (d_2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd2_pos.ne'
      rw [h₁ i, h₂ i, eq1, eq2, map_add, map_zsmul, map_zsmul]
      simp only [zsmul_eq_mul]
      push_cast
      field_simp [hk1, hk2]
  zero_mem' := ⟨0, 0, fun i => by simp⟩
  smul_mem' := by
    rintro a d ⟨c, m, h⟩
    refine ⟨a * c, m, fun i => ?_⟩
    change a * d.1 i = (a * c) * (fan.stackyRayGen i m : ℚ)
    rw [h i, mul_assoc]

/-- `Gal(E/K)`-invariant rational Picard rank `ρ(𝒳) = dim_ℚ (Pic(𝒳_E)_ℚ)^G` (equal to
`rank Pic(X_Σ)` on the coarse simplicial toric variety `X_Σ`; Borisov–Chen–Smith, *J. Amer. Math.
Soc.* **18** (2005), Proposition 3.3; Darda–Yasuda, `arXiv:2311.02012`, §3.3). -/
def stackyPicardRank {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : ℕ :=
  Module.finrank ℚ (gInvariantStackyDiv fan ⧸ gInvariantPrincipalStackyDiv fan)

/-- Automatic cone-agreement identity for simplicial coordinates across intersecting cones: if
`x ∈ Cone(τ₁) ∩ Cone(τ₂)` and `i ∈ τ₁ ∩ τ₂`, then `D_{τ₂} · x(m̃_{τ₁, i}) = D_{τ₁} · x(m̃_{τ₂, i})`
(Darda–Yasuda, `arXiv:2311.02012`, Lemma 3.1.2). -/
lemma scaledDualChar_cross_eq {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (x : M →+ ℝ)
    {τ₁ τ₂ : Finset R} (hτ₁ : τ₁ ∈ fan.maxCones) (hτ₂ : τ₂ ∈ fan.maxCones)
    (hx₁ : ∀ a ∈ τ₁, 0 ≤ x (fan.scaledDualChar τ₁ hτ₁ a))
    (hx₂ : ∀ b ∈ τ₂, 0 ≤ x (fan.scaledDualChar τ₂ hτ₂ b))
    {i : R} (hi₁ : i ∈ τ₁) (hi₂ : i ∈ τ₂) :
    (fan.coneIndex τ₂ hτ₂ : ℝ) * x (fan.scaledDualChar τ₁ hτ₁ i) =
      (fan.coneIndex τ₁ hτ₁ : ℝ) * x (fan.scaledDualChar τ₂ hτ₂ i) := by
  have hspan := congrArg x (fan.simplicial_span hτ₂ (fan.scaledDualChar τ₁ hτ₁ i))
  rw [map_zsmul, map_sum, zsmul_eq_mul, Int.cast_natCast] at hspan
  rw [hspan]
  have hterm : ∀ j ∈ τ₂,
      x ((fan.stackyRayGen j (fan.scaledDualChar τ₁ hτ₁ i)) • fan.scaledDualChar τ₂ hτ₂ j) =
        if j = i then (fan.coneIndex τ₁ hτ₁ : ℝ) * x (fan.scaledDualChar τ₂ hτ₂ i) else 0 := by
    intro j hj₂
    rw [map_zsmul, zsmul_eq_mul]
    by_cases hpos : 0 < x (fan.scaledDualChar τ₂ hτ₂ j)
    · have hj₁ : j ∈ τ₁ := fan.fan_cone_inter x hτ₂ hτ₁ hx₂ hx₁ j hj₂ hpos
      rw [fan.simplicial_dual_pairing hτ₁ hi₁ hj₁]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hij, hji]
    · have hx0 : x (fan.scaledDualChar τ₂ hτ₂ j) = 0 := le_antisymm (not_lt.mp hpos) (hx₂ j hj₂)
      by_cases hji : j = i
      · subst hji; simp [hx0]
      · simp [hji, hx0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' τ₂ i, ite_eq_left hi₂]

/-- Real stacky cone coordinate `a_i(x) ∈ ℝ_{\ge 0}` (`i ∈ R`) of `x ∈ N_{rig, ℝ}`, expanding
`x = ∑_{i ∈ R} a_i(x) b_i` uniquely inside the minimal cone containing `x`
(Darda–Yasuda, `arXiv:2311.02012`, Lemma 3.1.2). -/
def stackyCoordReal {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (x : M →+ ℝ) (i : R) : ℝ :=
  let τ := (fan.fan_complete x).choose
  let hτ := (fan.fan_complete x).choose_spec.choose
  if i ∈ τ then x (fan.scaledDualChar τ hτ i) / (fan.coneIndex τ hτ : ℝ) else 0

lemma stackyCoordReal_eq_of_mem_cone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (x : M →+ ℝ)
    {τ : Finset R} (hτ : τ ∈ fan.maxCones)
    (hx : ∀ j ∈ τ, 0 ≤ x (fan.scaledDualChar τ hτ j)) (i : R) :
    stackyCoordReal fan x i =
      if i ∈ τ then x (fan.scaledDualChar τ hτ i) / (fan.coneIndex τ hτ : ℝ) else 0 := by
  unfold stackyCoordReal
  dsimp only
  set τ₀ := (fan.fan_complete x).choose
  set hτ₀ := (fan.fan_complete x).choose_spec.choose
  have hx₀ : ∀ j ∈ τ₀, 0 ≤ x (fan.scaledDualChar τ₀ hτ₀ j) :=
    (fan.fan_complete x).choose_spec.choose_spec
  have hD₀ : (0 : ℝ) < (fan.coneIndex τ₀ hτ₀ : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (fan.coneIndex_pos hτ₀))
  have hD : (0 : ℝ) < (fan.coneIndex τ hτ : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (fan.coneIndex_pos hτ))
  by_cases hi₀ : i ∈ τ₀
  · rw [ite_eq_left hi₀]
    by_cases hi : i ∈ τ
    · rw [ite_eq_left hi, div_eq_div_iff hD₀.ne' hD.ne']
      have hcross := scaledDualChar_cross_eq fan x hτ₀ hτ hx₀ hx hi₀ hi
      linarith
    · rw [ite_eq_right hi]
      have hx0 : x (fan.scaledDualChar τ₀ hτ₀ i) = 0 := by
        by_contra hne
        have hpos : 0 < x (fan.scaledDualChar τ₀ hτ₀ i) := lt_of_le_of_ne (hx₀ i hi₀) (Ne.symm hne)
        exact hi (fan.fan_cone_inter x hτ₀ hτ hx₀ hx i hi₀ hpos)
      rw [hx0, zero_div]
  · rw [ite_eq_right hi₀]
    by_cases hi : i ∈ τ
    · rw [ite_eq_left hi]
      have hx0 : x (fan.scaledDualChar τ hτ i) = 0 := by
        by_contra hne
        have hpos : 0 < x (fan.scaledDualChar τ hτ i) := lt_of_le_of_ne (hx i hi) (Ne.symm hne)
        exact hi₀ (fan.fan_cone_inter x hτ hτ₀ hx hx₀ i hi hpos)
      rw [hx0, zero_div]
    · rw [ite_eq_right hi]

lemma stackyCoordReal_nonneg {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (x : M →+ ℝ) (i : R) :
    0 ≤ stackyCoordReal fan x i := by
  unfold stackyCoordReal
  dsimp only
  set τ₀ := (fan.fan_complete x).choose
  set hτ₀ := (fan.fan_complete x).choose_spec.choose
  have hx₀ := (fan.fan_complete x).choose_spec.choose_spec
  split_ifs with hi
  · exact div_nonneg (hx₀ i hi) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Exact rational stacky cone coordinate `a_i(y) ∈ ℚ_{\ge 0}` (`i ∈ R`) of an integral cocharacter
`y ∈ N_rig = Hom_ℤ(M, ℤ)` (Darda–Yasuda, `arXiv:2311.02012`, Lemma 3.1.2). -/
def stackyCoordRat {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (y : M →+ ℤ) (i : R) : ℚ :=
  let xℝ : M →+ ℝ := (Int.castAddHom ℝ).comp y
  let τ := (fan.fan_complete xℝ).choose
  let hτ := (fan.fan_complete xℝ).choose_spec.choose
  if i ∈ τ then (y (fan.scaledDualChar τ hτ i) : ℚ) / (fan.coneIndex τ hτ : ℚ) else 0

@[simp]
lemma cast_stackyCoordRat {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (y : M →+ ℤ) (i : R) :
    ((stackyCoordRat fan y i : ℚ) : ℝ) =
      stackyCoordReal fan ((Int.castAddHom ℝ).comp y) i := by
  unfold stackyCoordRat stackyCoordReal
  dsimp only
  split_ifs <;> simp

lemma stackyCoordRat_eq_of_mem_cone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (y : M →+ ℤ)
    {τ : Finset R} (hτ : τ ∈ fan.maxCones)
    (hy : ∀ j ∈ τ, 0 ≤ y (fan.scaledDualChar τ hτ j)) (i : R) :
    stackyCoordRat fan y i =
      if i ∈ τ then (y (fan.scaledDualChar τ hτ i) : ℚ) / (fan.coneIndex τ hτ : ℚ) else 0 := by
  apply Rat.cast_injective (α := ℝ)
  rw [cast_stackyCoordRat, stackyCoordReal_eq_of_mem_cone fan ((Int.castAddHom ℝ).comp y) hτ]
  · split_ifs <;> simp
  · intro j hj
    change (0 : ℝ) ≤ (y (fan.scaledDualChar τ hτ j) : ℝ)
    exact_mod_cast hy j hj

lemma stackyCoordRat_nonneg {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (y : M →+ ℤ) (i : R) :
    0 ≤ stackyCoordRat fan y i := by
  have h : (0 : ℝ) ≤ ((stackyCoordRat fan y i : ℚ) : ℝ) := by
    rw [cast_stackyCoordRat]
    exact stackyCoordReal_nonneg fan _ i
  exact_mod_cast h
/-! ## 2. Stacky Anticanonical Support Function, Twisted Sectors `Box(𝚺, ℓ)`, and Age -/

/-- Stacky anticanonical support function `ϕ_𝚺 : N_{rig, ℝ} → ℝ` of `ω_𝒳⁻¹ = ∑_{i ∈ R} E_i`,
assigning value `1` to every stacky ray generator `b_i` (`i ∈ R`):
`ϕ_𝚺(x) = ∑_{i ∈ R} a_i(x)` (Darda–Yasuda, `arXiv:2311.02012`, §3.3; `arXiv:2508.20434v2`, §6). -/
def stackyAnticanonicalSupport {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (x : M →+ ℝ) : ℝ :=
  ∑ i : R, stackyCoordReal fan x i

lemma stackyAnticanonicalSupport_eq_of_mem_cone {K E M R : Type*} [Field K] [Field E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (x : M →+ ℝ)
    {τ : Finset R} (hτ : τ ∈ fan.maxCones)
    (hx : ∀ j ∈ τ, 0 ≤ x (fan.scaledDualChar τ hτ j)) :
    stackyAnticanonicalSupport fan x =
      ∑ i ∈ τ, x (fan.scaledDualChar τ hτ i) / (fan.coneIndex τ hτ : ℝ) := by
  unfold stackyAnticanonicalSupport
  have h1 : ∀ i : R, stackyCoordReal fan x i =
      if i ∈ τ then x (fan.scaledDualChar τ hτ i) / (fan.coneIndex τ hτ : ℝ) else 0 :=
    stackyCoordReal_eq_of_mem_cone fan x hτ hx
  simp_rw [h1]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- Nefness (sublinearity / convexity in Batyrev–Tschinkel's positive boundary convention) of the
stacky anticanonical divisor `ω_𝒳⁻¹ = ∑_{i ∈ R} E_i` on `𝒳` (automatic Bigness holds since
`ϕ_𝚺(b_i) = 1 > 0` on all rays of the complete fan `Σ`). -/
def IsStackyAnticanonicalNef {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : Prop :=
  ∀ x y : M →+ ℝ, stackyAnticanonicalSupport fan (x + y) ≤
    stackyAnticanonicalSupport fan x + stackyAnticanonicalSupport fan y

/-- Base Batyrev–Tschinkel Weil height `H_{ω_𝒳⁻¹} : T(K) → ℝ` on the rigidified torus `T(K)`,
normalized across all places of `E` by `exp((1 / [E : K]) ∑_w ϕ_𝚺(X_w(t)))` (Darda–Yasuda,
`arXiv:2311.02012`, §3.3–§3.4; *J. Eur. Math. Soc.* **28** (2026), §4.1 & §7.2). -/
def stackyBaseHeight {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (t : TorusPoint K E M ρ) : ℝ :=
  Real.exp ((1 / (Module.finrank K E : ℝ)) *
    ∑ᶠ w : Place E, stackyAnticanonicalSupport fan (torusPlaceLog t w))

/-- Left `Gal(E/K)`-action on `N_rig = Hom_ℤ(M, ℤ)` dual to `ρ`: `(σ • y)(m) = y(ρ(σ⁻¹) m)`,
so that `σ • b_i = b_{σ · i}`. -/
def cocharGaloisAct {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (σ : Gal(E/K)) (y : M →+ ℤ) : M →+ ℤ where
  toFun m := y (ρ σ⁻¹ m)
  map_zero' := by simp
  map_add' m₁ m₂ := by simp

/-- An integral cocharacter `y ∈ N_rig` lies in the rigidified box `Box_rig(𝚺)` when all its
cone-independent rational stacky coordinates satisfy `0 ≤ a_i(y) < 1`
(Borisov–Chen–Smith, *J. Amer. Math. Soc.* **18** (2005), §4; Darda–Yasuda, `arXiv:2311.02012`,
Definition 3.1.3). -/
def IsBoxRigElem {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (y : M →+ ℤ) : Prop :=
  ∀ i : R, stackyCoordRat fan y i < 1

lemma finite_isBoxRigElem {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) :
    {y : M →+ ℤ | IsBoxRigElem fan y}.Finite := by
  let coneBox (τ : Finset R) : Set (M →+ ℤ) :=
    if hτ : τ ∈ fan.maxCones then
      {y : M →+ ℤ | ∀ i ∈ τ, 0 ≤ y (fan.scaledDualChar τ hτ i) ∧
        y (fan.scaledDualChar τ hτ i) < (fan.coneIndex τ hτ : ℤ)}
    else ∅
  have hcone_fin : ∀ τ ∈ fan.maxCones, (coneBox τ).Finite := by
    intro τ hτ
    dsimp only [coneBox]
    rw [dite_eq_left hτ]
    have hD_pos : 0 < fan.coneIndex τ hτ :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (fan.coneIndex_pos hτ)
    let enc : {y : M →+ ℤ | ∀ i ∈ τ, 0 ≤ y (fan.scaledDualChar τ hτ i) ∧
        y (fan.scaledDualChar τ hτ i) < (fan.coneIndex τ hτ : ℤ)} →
        (R → Fin (fan.coneIndex τ hτ)) :=
      fun y i =>
        if hi : i ∈ τ then
          ⟨(y.1 (fan.scaledDualChar τ hτ i)).toNat, by
            have h0 := (y.2 i hi).1
            have hlt := (y.2 i hi).2
            omega⟩
        else ⟨0, hD_pos⟩
    have henc_inj : Function.Injective enc := by
      intro y₁ y₂ h
      apply Subtype.ext
      ext m
      have hD_ne : (fan.coneIndex τ hτ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      apply mul_left_cancel₀ hD_ne
      have h1 : (fan.coneIndex τ hτ : ℤ) * y₁.1 m =
          ∑ i ∈ τ, (fan.stackyRayGen i m) * y₁.1 (fan.scaledDualChar τ hτ i) := by
        have hs := congrArg (y₁.1 : M →+ ℤ) (fan.simplicial_span hτ m)
        rw [map_zsmul, map_sum, zsmul_eq_mul, Int.cast_id] at hs
        rw [hs]
        refine Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
      have h2 : (fan.coneIndex τ hτ : ℤ) * y₂.1 m =
          ∑ i ∈ τ, (fan.stackyRayGen i m) * y₂.1 (fan.scaledDualChar τ hτ i) := by
        have hs := congrArg (y₂.1 : M →+ ℤ) (fan.simplicial_span hτ m)
        rw [map_zsmul, map_sum, zsmul_eq_mul, Int.cast_id] at hs
        rw [hs]
        refine Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
      rw [h1, h2]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_eq := congrArg (fun f => (f i).1) h
      dsimp only [enc] at hi_eq
      rw [dite_eq_left hi, dite_eq_left hi] at hi_eq
      have hto1 : ((y₁.1 (fan.scaledDualChar τ hτ i)).toNat : ℤ) =
          y₁.1 (fan.scaledDualChar τ hτ i) := Int.toNat_of_nonneg (y₁.2 i hi).1
      have hto2 : ((y₂.1 (fan.scaledDualChar τ hτ i)).toNat : ℤ) =
          y₂.1 (fan.scaledDualChar τ hτ i) := Int.toNat_of_nonneg (y₂.2 i hi).1
      have hval : y₁.1 (fan.scaledDualChar τ hτ i) = y₂.1 (fan.scaledDualChar τ hτ i) := by
        rw [← hto1, ← hto2]
        exact congrArg Nat.cast hi_eq
      rw [hval]
    have _ : Finite {y : M →+ ℤ | ∀ i ∈ τ, 0 ≤ y (fan.scaledDualChar τ hτ i) ∧
        y (fan.scaledDualChar τ hτ i) < (fan.coneIndex τ hτ : ℤ)} :=
      Finite.of_injective enc henc_inj
    exact Set.toFinite _
  refine (fan.maxCones.finite_toSet.biUnion hcone_fin).subset fun y hy => ?_
  let xℝ : M →+ ℝ := (Int.castAddHom ℝ).comp y
  let τ := (fan.fan_complete xℝ).choose
  let hτ := (fan.fan_complete xℝ).choose_spec.choose
  have hx := (fan.fan_complete xℝ).choose_spec.choose_spec
  have hy_nn : ∀ j ∈ τ, 0 ≤ y (fan.scaledDualChar τ hτ j) := fun j hj => by
    have h0' : (0 : ℝ) ≤ (y (fan.scaledDualChar τ hτ j) : ℝ) := hx j hj
    exact_mod_cast h0'
  refine Set.mem_biUnion hτ ?_
  dsimp only [coneBox]
  rw [dite_eq_left hτ]
  intro i hi
  have h0 : 0 ≤ y (fan.scaledDualChar τ hτ i) := hy_nn i hi
  have hcoord := stackyCoordRat_eq_of_mem_cone fan y hτ hy_nn i
  rw [ite_eq_left hi] at hcoord
  have hlt1 : (y (fan.scaledDualChar τ hτ i) : ℚ) / (fan.coneIndex τ hτ : ℚ) < 1 := by
    rw [← hcoord]
    exact hy i
  have hD_q : (0 : ℚ) < (fan.coneIndex τ hτ : ℚ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (fan.coneIndex_pos hτ))
  rw [div_lt_one hD_q] at hlt1
  exact ⟨h0, by exact_mod_cast hlt1⟩

/-- Finite type `Box_rig(𝚺)` of rigidified twisted-sector lattice elements. -/
abbrev BoxRig {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : Type _ :=
  {y : M →+ ℤ // IsBoxRigElem fan y}

instance instFintypeBoxRig {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : Fintype (BoxRig fan) :=
  (finite_isBoxRigElem fan).fintype

/-- The untwisted rigidified box element `0 ∈ Box_rig(𝚺)`. -/
def zeroBoxRig {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : BoxRig fan :=
  ⟨0, fun i => by
    unfold stackyCoordRat
    dsimp only
    split_ifs <;> simp⟩

/-- Fermionic shift (age) `age(y) = ∑_{i ∈ R} a_i(y) ∈ ℚ_{\ge 0}` of `y ∈ Box_rig(𝚺)`
(Borisov–Chen–Smith, *J. Amer. Math. Soc.* **18** (2005), §4; Darda–Yasuda, `arXiv:2311.02012`,
§3.2 & Lemma 3.2.2). -/
def boxRigAge {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (y : BoxRig fan) : ℚ :=
  ∑ i : R, stackyCoordRat fan y.1 i

/-- Finite sector group `∏_{j ∈ J_stab} (ℤ / ℓ_j ℤ)` of the diagonalizable generic stabilizer
`B𝒢 = ∏_{j ∈ J_stab} B𝛍_{ℓ_j, K}` (`π_0(𝒥_0 B𝛍_{ℓ, K}) ≅ ℤ / ℓℤ` with trivial `Gal(K̄/K)`-action and
`age ≡ 0`, in contrast to constant-group gerbes `B(ℤ / ℓℤ)`; Darda–Yasuda, *J. Eur. Math. Soc.*
**28** (2026), Example 2.15, p. 2359). -/
abbrev GenericStabilizerSector {J_stab : Type*} (ℓ : J_stab → ℕ) : Type _ :=
  ∀ j : J_stab, ZMod (ℓ j)

/-- Full finite box `Box(𝚺, ℓ) = Box_rig(𝚺) × ∏_{j ∈ J_stab} (ℤ / ℓ_j ℤ)` indexing the geometric
connected components `π_0(𝒥_0 𝒳_E)` of the rigidified cyclotomic inertia stack `𝒥_0 𝒳`
(Darda–Yasuda, `arXiv:2311.02012`, Lemma 3.1.4 & Proposition 3.2.1). -/
abbrev BoxElem {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) : Type _ :=
  BoxRig fan × GenericStabilizerSector ℓ

instance instFintypeBoxElem {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    [Fintype J_stab] {ℓ : J_stab → ℕ} [∀ j, NeZero (ℓ j)]
    (fan : SimplicialStackyFan M ρ R) : Fintype (BoxElem fan ℓ) :=
  instFintypeProd (BoxRig fan) (GenericStabilizerSector ℓ)

/-- The untwisted sector `Y_0 = (0, 0) ∈ Box(𝚺, ℓ)` corresponding to `𝒳 ⊂ 𝒥_0 𝒳`. -/
def untwistedBoxElem {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) : BoxElem fan ℓ :=
  (zeroBoxRig fan, 0)

/-- Predicate `Y ∈ Box*(𝚺, ℓ) = Box(𝚺, ℓ) \ {(0, 0)}` cutting out non-trivial twisted sectors
`π_0*(𝒥_0 𝒳_E)`. -/
def IsTwistedBoxElem {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) (Y : BoxElem fan ℓ) : Prop :=
  Y ≠ untwistedBoxElem fan ℓ

/-- Rational age `age(Y) = age(Y.1) ∈ ℚ_{\ge 0}` of a sector `Y ∈ Box(𝚺, ℓ)`
(Darda–Yasuda, `arXiv:2311.02012`, Lemma 3.2.2). -/
def boxAge {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) {ℓ : J_stab → ℕ} (Y : BoxElem fan ℓ) : ℚ :=
  boxRigAge fan Y.1
/-! ## 3. Galois Action on `Box(𝚺, ℓ)`, Box-Plus-Cone Sector Map, and Raised Stacky Heights -/

/-- Left `Gal(E/K)`-action on `N_{rig, ℝ} = Hom_ℤ(M, ℝ)` dual to `ρ`: `(σ • x)(m) = x(ρ(σ⁻¹) m)`. -/
def realCocharGaloisAct {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (σ : Gal(E/K)) (x : M →+ ℝ) : M →+ ℝ where
  toFun m := x (ρ σ⁻¹ m)
  map_zero' := by simp
  map_add' m₁ m₂ := by simp

lemma scaledDualChar_galois_rel {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (σ : Gal(E/K))
    {τ : Finset R} (hτ : τ ∈ fan.maxCones) {j : R} (hj : j ∈ τ) :
    let τ' := τ.map (fan.rayAct σ).toEmbedding
    let hτ' := fan.maxCones_equivariant σ hτ
    (fan.coneIndex τ hτ : ℤ) • (ρ σ⁻¹ (fan.scaledDualChar τ' hτ' (fan.rayAct σ j))) =
      (fan.coneIndex τ' hτ' : ℤ) • fan.scaledDualChar τ hτ j := by
  intro τ' hτ'
  rw [fan.simplicial_span hτ]
  have hj' : fan.rayAct σ j ∈ τ' := Finset.mem_map_of_mem _ hj
  have hterm : ∀ k ∈ τ,
      (fan.stackyRayGen k (ρ σ⁻¹ (fan.scaledDualChar τ' hτ' (fan.rayAct σ j)))) •
        fan.scaledDualChar τ hτ k =
        if k = j then (fan.coneIndex τ' hτ' : ℤ) • fan.scaledDualChar τ hτ j else 0 := by
    intro k hk
    have hk' : fan.rayAct σ k ∈ τ' := Finset.mem_map_of_mem _ hk
    have heq : fan.stackyRayGen k (ρ σ⁻¹ (fan.scaledDualChar τ' hτ' (fan.rayAct σ j))) =
        fan.stackyRayGen (fan.rayAct σ k) (fan.scaledDualChar τ' hτ' (fan.rayAct σ j)) := by
      have h1 := fan.stackyRayGen_equivariant σ k
        (ρ σ⁻¹ (fan.scaledDualChar τ' hτ' (fan.rayAct σ j)))
      have h2 : ρ σ (ρ σ⁻¹ (fan.scaledDualChar τ' hτ' (fan.rayAct σ j))) =
          fan.scaledDualChar τ' hτ' (fan.rayAct σ j) := by
        change ((ρ σ * ρ σ⁻¹) _) = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [h2] at h1
      exact h1.symm
    rw [heq, fan.simplicial_dual_pairing hτ' hj' hk']
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hjk : fan.rayAct σ j ≠ fan.rayAct σ k := fun h => hkj ((fan.rayAct σ).injective h.symm)
      rw [ite_eq_right hjk, ite_eq_right hkj, zero_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' τ j, ite_eq_left hj]

lemma stackyCoordReal_galois {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (σ : Gal(E/K)) (x : M →+ ℝ) (i : R) :
    stackyCoordReal fan (realCocharGaloisAct ρ σ x) (fan.rayAct σ i) =
      stackyCoordReal fan x i := by
  let τ := (fan.fan_complete x).choose
  let hτ := (fan.fan_complete x).choose_spec.choose
  have hx := (fan.fan_complete x).choose_spec.choose_spec
  let τ' := τ.map (fan.rayAct σ).toEmbedding
  have hτ' : τ' ∈ fan.maxCones := fan.maxCones_equivariant σ hτ
  have hD : (0 : ℝ) < (fan.coneIndex τ hτ : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (fan.coneIndex_pos hτ))
  have hD' : (0 : ℝ) < (fan.coneIndex τ' hτ' : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (fan.coneIndex_pos hτ'))
  have hx' : ∀ j' ∈ τ', 0 ≤ realCocharGaloisAct ρ σ x (fan.scaledDualChar τ' hτ' j') := by
    intro j' hj'
    rcases Finset.mem_map.mp hj' with ⟨j, hj, rfl⟩
    have hrel := congrArg x (scaledDualChar_galois_rel fan σ hτ hj)
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, Int.cast_natCast] at hrel
    change 0 ≤ x (ρ σ⁻¹ (fan.scaledDualChar τ' hτ' (fan.rayAct σ j)))
    have hnn : 0 ≤ (fan.coneIndex τ' hτ' : ℝ) * x (fan.scaledDualChar τ hτ j) :=
      mul_nonneg hD'.le (hx j hj)
    rw [← hrel] at hnn
    exact nonneg_of_mul_nonneg_right hnn hD
  rw [stackyCoordReal_eq_of_mem_cone fan _ hτ' hx', stackyCoordReal_eq_of_mem_cone fan x hτ hx]
  have hmem_iff : fan.rayAct σ i ∈ τ' ↔ i ∈ τ := by
    simp [τ']
  by_cases hi : i ∈ τ
  · rw [ite_eq_left (hmem_iff.mpr hi), ite_eq_left hi, div_eq_div_iff hD'.ne' hD.ne']
    have hrel := congrArg x (scaledDualChar_galois_rel fan σ hτ hi)
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, Int.cast_natCast] at hrel
    change x (ρ σ⁻¹ (fan.scaledDualChar τ' hτ' (fan.rayAct σ i))) * (fan.coneIndex τ hτ : ℝ) = _
    linarith
  · rw [ite_eq_right (mt hmem_iff.mp hi), ite_eq_right hi]

lemma stackyCoordRat_galois {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (σ : Gal(E/K)) (y : M →+ ℤ) (i : R) :
    stackyCoordRat fan (cocharGaloisAct ρ σ y) (fan.rayAct σ i) =
      stackyCoordRat fan y i := by
  apply Rat.cast_injective (α := ℝ)
  rw [cast_stackyCoordRat, cast_stackyCoordRat]
  have hcast : (Int.castAddHom ℝ).comp (cocharGaloisAct ρ σ y) =
      realCocharGaloisAct ρ σ ((Int.castAddHom ℝ).comp y) := by
    ext m; rfl
  rw [hcast, stackyCoordReal_galois]

/-- Left `Gal(E/K)`-action on `Box_rig(𝚺)`. -/
@[instance_reducible]
def boxRigMulAction {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : MulAction Gal(E/K) (BoxRig fan) where
  smul σ y :=
    ⟨cocharGaloisAct ρ σ y.1, fun i => by
      have heq : i = fan.rayAct σ (fan.rayAct σ⁻¹ i) := by
        change i = (fan.rayAct σ * fan.rayAct σ⁻¹) i
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [heq, stackyCoordRat_galois]
      exact y.2 (fan.rayAct σ⁻¹ i)⟩
  one_smul y := by
    apply Subtype.ext; ext m
    change y.1 (ρ (1 : Gal(E/K))⁻¹ m) = y.1 m
    rw [inv_one, map_one]; rfl
  mul_smul σ₁ σ₂ y := by
    apply Subtype.ext; ext m
    change y.1 (ρ (σ₁ * σ₂)⁻¹ m) = y.1 (ρ σ₂⁻¹ (ρ σ₁⁻¹ m))
    rw [mul_inv_rev, map_mul]; rfl

/-- Left `Gal(E/K)`-action on `Box(𝚺, ℓ) = Box_rig(𝚺) × ∏_{j ∈ J_stab} (ℤ / ℓ_j ℤ)` (acting on
`Box_rig(𝚺)` via `ρ` and trivially on the cyclotomic generic stabilizer sectors `B𝛍_{ℓ_j}`;
Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Example 2.15). -/
@[instance_reducible]
def boxMulAction {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) : MulAction Gal(E/K) (BoxElem fan ℓ) where
  smul σ Y :=
    letI : MulAction Gal(E/K) (BoxRig fan) := boxRigMulAction fan
    (σ • Y.1, Y.2)
  one_smul Y := by
    let : MulAction Gal(E/K) (BoxRig fan) := boxRigMulAction fan
    ext1
    · exact one_smul Gal(E/K) Y.1
    · rfl
  mul_smul σ₁ σ₂ Y := by
    let : MulAction Gal(E/K) (BoxRig fan) := boxRigMulAction fan
    ext1
    · exact mul_smul σ₁ σ₂ Y.1
    · rfl

lemma boxAge_galois {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) {ℓ : J_stab → ℕ} (σ : Gal(E/K)) (Y : BoxElem fan ℓ) :
    letI : MulAction Gal(E/K) (BoxElem fan ℓ) := boxMulAction fan ℓ
    boxAge fan (σ • Y) = boxAge fan Y := by
  let : MulAction Gal(E/K) (BoxElem fan ℓ) := boxMulAction fan ℓ
  unfold boxAge boxRigAge
  have hperm : ∑ i : R, stackyCoordRat fan (cocharGaloisAct ρ σ Y.1.1) i =
      ∑ i : R, stackyCoordRat fan (cocharGaloisAct ρ σ Y.1.1) (fan.rayAct σ i) :=
    (Equiv.sum_comp (fan.rayAct σ) (fun i => stackyCoordRat fan (cocharGaloisAct ρ σ Y.1.1) i)).symm
  change ∑ i : R, stackyCoordRat fan (cocharGaloisAct ρ σ Y.1.1) i = _
  rw [hperm]
  refine Finset.sum_congr rfl fun i _ => stackyCoordRat_galois fan σ Y.1.1 i

/-- Cone-floor multiplicity vector `⌊a_i(y)⌋ ∈ ℕ` (`i ∈ R`) of `y ∈ N_rig` in the Darda–Yasuda
box-plus-cone decomposition `y = y_box + ∑_{i ∈ R} ⌊a_i(y)⌋ b_i` (`arXiv:2311.02012`, Lemma 3.1.5). -/
def cocharConeFloor {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (y : M →+ ℤ) (i : R) : ℕ :=
  ⌊stackyCoordRat fan y i⌋.toNat

/-- Rigidified box component `y_box = y - ∑_{i ∈ R} ⌊a_i(y)⌋ b_i ∈ Box_rig(𝚺)` of `y ∈ N_rig`
(Darda–Yasuda, `arXiv:2311.02012`, Lemma 3.1.5). -/
def cocharBoxRig {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (y : M →+ ℤ) : BoxRig fan :=
  ⟨y - ∑ i : R, (cocharConeFloor fan y i : ℤ) • fan.stackyRayGen i, by
    let xℝ : M →+ ℝ := (Int.castAddHom ℝ).comp y
    set τ := (fan.fan_complete xℝ).choose
    set hτ := (fan.fan_complete xℝ).choose_spec.choose
    have hx := (fan.fan_complete xℝ).choose_spec.choose_spec
    have hy_nn : ∀ j ∈ τ, 0 ≤ y (fan.scaledDualChar τ hτ j) := fun j hj => by
      have h' : (0 : ℝ) ≤ (y (fan.scaledDualChar τ hτ j) : ℝ) := hx j hj
      exact_mod_cast h'
    have hfloor_out : ∀ i : R, i ∉ τ → cocharConeFloor fan y i = 0 := by
      intro i hi
      unfold cocharConeFloor
      rw [stackyCoordRat_eq_of_mem_cone fan y hτ hy_nn i, ite_eq_right hi]
      simp
    have hval_cone : ∀ j ∈ τ,
        (y - ∑ i : R, (cocharConeFloor fan y i : ℤ) • fan.stackyRayGen i)
          (fan.scaledDualChar τ hτ j) =
          y (fan.scaledDualChar τ hτ j) -
            (cocharConeFloor fan y j : ℤ) * (fan.coneIndex τ hτ : ℤ) := by
      intro j hj
      rw [AddMonoidHom.sub_apply, AddMonoidHom.finsetSum_apply]
      have hsum_τ : ∑ i : R, ((cocharConeFloor fan y i : ℤ) • fan.stackyRayGen i)
          (fan.scaledDualChar τ hτ j) =
          ∑ i ∈ τ, ((cocharConeFloor fan y i : ℤ) • fan.stackyRayGen i)
            (fan.scaledDualChar τ hτ j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ τ) fun i _ hi => ?_
        rw [hfloor_out i hi]; simp
      rw [hsum_τ]
      have hterm : ∀ i ∈ τ,
          ((cocharConeFloor fan y i : ℤ) • fan.stackyRayGen i) (fan.scaledDualChar τ hτ j) =
            if i = j then (cocharConeFloor fan y j : ℤ) * (fan.coneIndex τ hτ : ℤ) else 0 := by
        intro i hi
        rw [AddMonoidHom.zsmul_apply, zsmul_eq_mul, Int.cast_id, fan.simplicial_dual_pairing hτ hj hi]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hji : j ≠ i := Ne.symm hij
          rw [ite_eq_right hji, ite_eq_right hij, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' τ j, ite_eq_left hj]
    have hD_q : (0 : ℚ) < (fan.coneIndex τ hτ : ℚ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (fan.coneIndex_pos hτ))
    have hbox_nn : ∀ j ∈ τ,
        0 ≤ (y - ∑ i : R, (cocharConeFloor fan y i : ℤ) • fan.stackyRayGen i)
          (fan.scaledDualChar τ hτ j) := by
      intro j hj
      rw [hval_cone j hj]
      have hnn := stackyCoordRat_nonneg fan y j
      have hto : ((cocharConeFloor fan y j : ℤ) : ℚ) = (⌊stackyCoordRat fan y j⌋ : ℚ) := by
        unfold cocharConeFloor
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
      have hle : (⌊stackyCoordRat fan y j⌋ : ℚ) ≤ stackyCoordRat fan y j :=
        Int.floor_le _
      rw [← hto, stackyCoordRat_eq_of_mem_cone fan y hτ hy_nn j, ite_eq_left hj,
        le_div_iff₀ hD_q] at hle
      have hle_z : (cocharConeFloor fan y j : ℤ) * (fan.coneIndex τ hτ : ℤ) ≤
          y (fan.scaledDualChar τ hτ j) := by exact_mod_cast hle
      omega
    intro i
    rw [stackyCoordRat_eq_of_mem_cone fan _ hτ hbox_nn i]
    by_cases hi : i ∈ τ
    · rw [ite_eq_left hi, hval_cone i hi, div_lt_one hD_q]
      have hnn := stackyCoordRat_nonneg fan y i
      have hto : ((cocharConeFloor fan y i : ℤ) : ℚ) = (⌊stackyCoordRat fan y i⌋ : ℚ) := by
        unfold cocharConeFloor
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
      have hlt : stackyCoordRat fan y i < (⌊stackyCoordRat fan y i⌋ : ℚ) + 1 :=
        Int.lt_floor_add_one _
      rw [← hto, stackyCoordRat_eq_of_mem_cone fan y hτ hy_nn i, ite_eq_left hi,
        div_lt_iff₀ hD_q] at hlt
      have hlt_z : y (fan.scaledDualChar τ hτ i) <
          ((cocharConeFloor fan y i : ℤ) + 1) * (fan.coneIndex τ hτ : ℤ) := by
        exact_mod_cast hlt
      have hsub_z : y (fan.scaledDualChar τ hτ i) -
          (cocharConeFloor fan y i : ℤ) * (fan.coneIndex τ hτ : ℤ) <
          (fan.coneIndex τ hτ : ℤ) := by linarith
      exact_mod_cast hsub_z
    · rw [ite_eq_right hi]; norm_num⟩

/-- Darda–Yasuda box-plus-cone sector projection `(y, g) ↦ (y_box, g - ∑_{i ∈ R} ⌊a_i(y)⌋ β_tor(i))`
from `N_rig × ∏_{j ∈ J_stab} (ℤ / ℓ_j ℤ)` onto `Box(𝚺, ℓ)`, allowing non-trivial banded `𝒢`-gerbes
with `Gal(E/K)`-invariant torsion ray components `torRayGen : R → GenericStabilizerSector ℓ`
(`arXiv:2311.02012`, Lemma 3.1.5 & Proposition 3.4.3). -/
def localTwistedSector {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) {ℓ : J_stab → ℕ}
    (torRayGen : R → GenericStabilizerSector ℓ)
    (y : M →+ ℤ) (g : GenericStabilizerSector ℓ) : BoxElem fan ℓ :=
  (cocharBoxRig fan y, g - ∑ i : R, (cocharConeFloor fan y i : ℕ) • torRayGen i)
/-! ## 4. Stacky Torus `K`-Points, Raised Heights, Darda–Yasuda & Yasuda Exponents, and Orbifold Effective Cone -/

/-- Subgroup `(Kˣ)^n ≤ Kˣ` of `n`-th powers in `Kˣ`. -/
def powUnitSubgroup (K : Type*) [Field K] (n : ℕ) : Subgroup Kˣ :=
  (powMonoidHom n).range

/-- Isomorphism classes `∏_{j ∈ J_stab} Kˣ / (Kˣ)^{ℓ_j}` of `K`-rational points of the finite
diagonalizable generic stabilizer `B𝒢 = ∏_{j ∈ J_stab} B𝛍_{ℓ_j, K}` (Hilbert's Theorem 90:
`H¹_fppf(K, 𝛍_ℓ) ≅ Kˣ / (Kˣ)^ℓ`). -/
abbrev GenericStabilizerPoint (K : Type*) [Field K] {J_stab : Type*} (ℓ : J_stab → ℕ) : Type _ :=
  ∀ j : J_stab, Kˣ ⧸ powUnitSubgroup K (ℓ j)

/-- A `K`-rational point `t̃ = (t, ξ) ∈ 𝒯(K) = T(K) × ∏_{j ∈ J_stab} Kˣ / (Kˣ)^{ℓ_j}` of the open
dense stacky torus `𝒯 ⊂ 𝒳` over `K`. -/
abbrev StackyTorusPoint (K E M : Type*) [Field K] [Field E] [Algebra K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) {J_stab : Type*} (ℓ : J_stab → ℕ) : Type _ :=
  TorusPoint K E M ρ × GenericStabilizerPoint K ℓ

/-- Local valuation modulo `ℓ` homomorphism `Kˣ / (Kˣ)^ℓ → ℤ / ℓℤ` at a finite place `v : FinPlace K`. -/
def unitOrdModHom {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (n : ℕ) :
    (Kˣ ⧸ powUnitSubgroup K n) →* Multiplicative (ZMod n) :=
  QuotientGroup.lift (powUnitSubgroup K n)
    { toFun := fun u =>
        Multiplicative.ofAdd ((-WithZero.log (v.valuation K (u : K)) : ℤ) : ZMod n)
      map_one' := by simp
      map_mul' := fun u₁ u₂ => by
        have h1 : v.valuation K (u₁ : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
        have h2 : v.valuation K (u₂ : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
        rw [Units.val_mul, map_mul, WithZero.log_mul h1 h2, ← ofAdd_add]
        congr 1
        push_cast
        ring }
    (by
      rintro _ ⟨u, rfl⟩
      change Multiplicative.ofAdd ((-WithZero.log (v.valuation K ((u ^ n : Kˣ) : K)) : ℤ) : ZMod n) = 1
      have hu_ne : v.valuation K (u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
      have hpow_log : ∀ k : ℕ,
          WithZero.log (v.valuation K ((u ^ k : Kˣ) : K)) =
            (k : ℤ) * WithZero.log (v.valuation K (u : K)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hk_ne : v.valuation K ((u ^ k : Kˣ) : K) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
          rw [pow_succ, Units.val_mul, map_mul, WithZero.log_mul hk_ne hu_ne, ih]
          push_cast
          ring
      rw [hpow_log n]
      have hz : ((-((n : ℤ) * WithZero.log (v.valuation K (u : K))) : ℤ) : ZMod n) = 0 := by
        push_cast
        simp
      rw [hz, ofAdd_zero])

/-- Local Kummer valuation sector `(ord_v(ξ_j) mod ℓ_j)_{j ∈ J_stab} ∈ ∏_{j ∈ J_stab} (ℤ / ℓ_j ℤ)`
of `ξ ∈ B𝒢(K)` at a finite place `v : FinPlace K`. -/
def kummerSectorAt {K : Type*} [Field K] [NumberField K] {J_stab : Type*} {ℓ : J_stab → ℕ}
    (v : FinPlace K) (ξ : GenericStabilizerPoint K ℓ) : GenericStabilizerSector ℓ :=
  fun j => Multiplicative.toAdd (unitOrdModHom v (ℓ j) (ξ j))

/-- Chosen finite place of `E` above `v : FinPlace K`. -/
def stackyChosenFinAbove (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : FinPlace K) : FinPlace E :=
  (Classical.arbitrary (FinPlace.Above (algebraMap K E) v)).1

/-- Local twisted sector `box_v(t, ξ) ∈ Box(𝚺, ℓ)` of `t̃ = (t, ξ) ∈ 𝒯(K)` at an unramified finite
place `v : FinPlace K` (Darda–Yasuda, `arXiv:2311.02012`, Proposition 3.4.3). -/
def pointSectorAt {K E M R J_stab : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) {ℓ : J_stab → ℕ}
    (torRayGen : R → GenericStabilizerSector ℓ)
    (pt : StackyTorusPoint K E M ρ ℓ) (v : FinPlace K) : BoxElem fan ℓ :=
  localTwistedSector fan torRayGen
    (torusFinValuation pt.1 (stackyChosenFinAbove K E v))
    (kummerSectorAt v pt.2)

/-- A `Gal(E/K)`-invariant real function `c : Box(𝚺, ℓ) → ℝ` is an **adequate raising function**
when `c(0, 0) = 0` on the untwisted sector and `age(Y) + c(Y) ≥ 1` on every non-trivial twisted
sector `Y ∈ Box*(𝚺, ℓ)` (Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Definitions 4.1 & 5.2). -/
structure IsAdequateRaisingFunction {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ)
    (c : BoxElem fan ℓ → ℝ) : Prop where
  /-- Zero value on the untwisted sector `Y_0 = (0, 0)`. -/
  untwisted_zero : c (untwistedBoxElem fan ℓ) = 0
  /-- `Gal(E/K)`-invariance across geometric inertia components. -/
  galois_invariant :
    letI : MulAction Gal(E/K) (BoxElem fan ℓ) := boxMulAction fan ℓ
    ∀ (σ : Gal(E/K)) (Y : BoxElem fan ℓ), c (σ • Y) = c Y
  /-- Adequacy lower bound `1 ≤ age(Y) + c(Y)` for every `Y ∈ Box*(𝚺, ℓ)`. -/
  adequate : ∀ Y : BoxElem fan ℓ, IsTwistedBoxElem fan ℓ Y →
    1 ≤ (boxAge fan Y : ℝ) + c Y

/-- The canonical **orbifold anticanonical raising function** `c_orb(Y) = 1 - age(Y)` defining
`K_{𝒳, orb}⁻¹ = (ω_𝒳⁻¹, 1 - age)` (Darda–Yasuda, `arXiv:2311.02012`, §3.3 & Theorem 1.3.1;
*J. Eur. Math. Soc.* **28** (2026), §5.1). -/
def orbifoldAnticanonicalRaising {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) (Y : BoxElem fan ℓ) : ℝ :=
  if Y = untwistedBoxElem fan ℓ then 0 else 1 - (boxAge fan Y : ℝ)

/-- Raised stacky Batyrev–Manin height `H_{(ω_𝒳⁻¹, c), S} : 𝒯(K) → ℝ` outside a finite set of
places `S` of `K` containing `toricBadPlaces K E`, multiplying the base Weil height `H_{ω_𝒳⁻¹}(t)`
by `∏_{v ∉ S} (N𝔭_v)^{c(box_v(t, ξ))}` (Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026),
Definition 4.3, p. 2366; `arXiv:2311.02012`, §3.4). -/
def stackyRaisedHeight {K E M R J_stab : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) {ℓ : J_stab → ℕ}
    (torRayGen : R → GenericStabilizerSector ℓ)
    (c : BoxElem fan ℓ → ℝ) (S : Set (Place K))
    (pt : StackyTorusPoint K E M ρ ℓ) : ℝ :=
  stackyBaseHeight fan pt.1 *
    Real.exp (∑ᶠ v : FinPlace K,
      if Place.fin v ∉ S then
        Real.log (v.asIdeal.absNorm : ℝ) * c (pointSectorAt fan torRayGen pt v)
      else 0)

/-- Counting function `N(𝒯(K), H_{(ω_𝒳⁻¹, c), S}, B)` of `t̃ ∈ 𝒯(K)` with raised stacky height
at most `B` (counting on the open dense stacky torus `𝒯(K)`, corresponding to the thin boundary
complement `Z = (𝒳 \ 𝒯)(K)`; Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Conjecture 5.6). -/
def stackyPointCount {K E M R J_stab : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) {ℓ : J_stab → ℕ}
    (torRayGen : R → GenericStabilizerSector ℓ)
    (c : BoxElem fan ℓ → ℝ) (S : Set (Place K)) (B : ℝ) : ℕ :=
  {pt : StackyTorusPoint K E M ρ ℓ | stackyRaisedHeight fan torRayGen c S pt ≤ B}.ncard

/-- Predicate cutting out `c`-junior twisted sectors `Y ∈ Box*(𝚺, ℓ)` satisfying the critical
weight-`1` condition `age(Y) + c(Y) = 1` (Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), §5.2). -/
def IsCJuniorBoxElem {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ)
    (c : BoxElem fan ℓ → ℝ) (Y : BoxElem fan ℓ) : Prop :=
  IsTwistedBoxElem fan ℓ Y ∧ (boxAge fan Y : ℝ) + c Y = 1

/-- Number `j_c(𝒳) = #{O ∈ Box*(𝚺, ℓ) / G : age(O) + c(O) = 1}` of `Gal(E/K)`-orbits of `c`-junior
twisted sectors (Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Conjecture 5.6). -/
def cJuniorOrbitCount {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ)
    (c : BoxElem fan ℓ → ℝ) : ℕ :=
  letI : MulAction Gal(E/K) (BoxElem fan ℓ) := boxMulAction fan ℓ
  Nat.card (Quotient.mk (MulAction.orbitRel Gal(E/K) (BoxElem fan ℓ)) ''
    {Y : BoxElem fan ℓ | IsCJuniorBoxElem fan ℓ c Y})

/-- Darda–Yasuda's predicted logarithmic Manin exponent
`b(K, 𝒳, (ω_𝒳⁻¹, c)) = ρ(𝒳) + j_c(𝒳) = #(R / G) + #{O ∈ Box*(𝚺, ℓ) / G : age(O) + c(O) = 1}`
for a non-split `K`-anisotropic toric Deligne–Mumford stack `𝒳`
(Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Conjecture 5.6 & Conjecture 9.10). -/
def dardaYasudaLogExponent {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ)
    (c : BoxElem fan ℓ → ℝ) : ℕ :=
  stackyRayOrbitCount fan + cJuniorOrbitCount fan ℓ c

/-- Total number `#(Box*(𝚺, ℓ) / G) = #π_0*(𝒥_0 𝒳)` of `Gal(E/K)`-orbits of non-trivial twisted
sectors (the sector jump `j_{1 - age}(𝒳)` for the orbifold anticanonical bundle `K_{𝒳, orb}⁻¹`). -/
def twistedSectorOrbitCount {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) : ℕ :=
  letI : MulAction Gal(E/K) (BoxElem fan ℓ) := boxMulAction fan ℓ
  Nat.card (Quotient.mk (MulAction.orbitRel Gal(E/K) (BoxElem fan ℓ)) ''
    {Y : BoxElem fan ℓ | IsTwistedBoxElem fan ℓ Y})

/-- Primitivity of a lattice vector `y ∈ N_rig = Hom_ℤ(M, ℤ)`: `y ≠ 0` and `y` is not a non-unit
integer multiple `k • z` (`k ≠ ±1`). -/
def IsPrimitiveCochar {M : Type*} [AddCommGroup M] (y : M →+ ℤ) : Prop :=
  y ≠ 0 ∧ ∀ (k : ℤ) (z : M →+ ℤ), y = k • z → k = 1 ∨ k = -1

/-- A simplicial stacky fan `𝚺` models the crepant canonical orbifold stack `𝒳_can → X_Σ` over a
simplicial toric variety `X_Σ` with **canonical quotient singularities** (and trivial codimension-`1`
stabilizers, i.e., zero root-stack ramification along boundary divisors) when every ray generator
`b_i ∈ N_rig` is primitive and Reid–Tai's canonical singularity criterion `1 ≤ age(y)` holds for
every non-zero `y ∈ Box_rig*(𝚺)` (Cox–Little–Schenck, Theorem 11.4.8; Darda–Yasuda, *J. Eur. Math.
Soc.* **28** (2026), §7.2 & Conjecture 7.6). -/
structure IsCanonicalStackyFan {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : Prop where
  /-- Every stacky ray generator `b_i` is primitive in `N_rig` (no divisor root-stack weights). -/
  primitive_rays : ∀ i : R, IsPrimitiveCochar (fan.stackyRayGen i)
  /-- Reid–Tai canonical singularity inequality `1 ≤ age(y)` on `Box_rig*(𝚺)`. -/
  age_ge_one : ∀ y : BoxRig fan, y ≠ zeroBoxRig fan → 1 ≤ boxRigAge fan y

/-- Yasuda's discrepancy-zero junior sector count `δ(K, X_Σ) = #{O ∈ Box_rig*(𝚺) / G : age(O) = 1}`
for a canonical-quotient toric variety `X_Σ` (Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026),
§7.2 & Conjecture 7.6). -/
def canonicalJuniorOrbitCount {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : ℕ :=
  letI : MulAction Gal(E/K) (BoxRig fan) := boxRigMulAction fan
  Nat.card (Quotient.mk (MulAction.orbitRel Gal(E/K) (BoxRig fan)) ''
    {y : BoxRig fan | y ≠ zeroBoxRig fan ∧ boxRigAge fan y = 1})

/-- Yasuda's Conjecture 7.6 logarithmic exponent `rank Pic(X_Σ) + δ(K, X_Σ)` for anticanonical
rational points on a non-split `K`-anisotropic canonical-quotient Fano/weak-Fano toric variety
`X_Σ` (Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Conjecture 7.6). -/
def yasudaCanonicalLogExponent {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) : ℕ :=
  stackyPicardRank fan + canonicalJuniorOrbitCount fan

/-- Counting function `N(T(K), H_{-K_{X_Σ}}, B)` of `t ∈ T(K) = (X_Σ \ D_Σ)(K)` of anticanonical
Batyrev–Tschinkel height `stackyBaseHeight 𝚺 t ≤ B` (independent of any finite place set `S`). -/
def canonicalToricPointCount {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (B : ℝ) : ℕ :=
  {t : TorusPoint K E M ρ | stackyBaseHeight fan t ≤ B}.ncard

/-- Geometric orbifold divisor space `ℝ^R × ℝ^{Box*(𝚺, ℓ)}` generated by boundary classes `[E_i]`
(`i ∈ R`) and twisted-sector basis classes `u_Y` (`Y ∈ Box*(𝚺, ℓ)`)
(Darda–Yasuda, `arXiv:2508.20434v2`, §3 & Theorem 1.1). -/
abbrev GeometricOrbifoldDivSpace {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) : Type _ :=
  (R → ℝ) × ({Y : BoxElem fan ℓ // IsTwistedBoxElem fan ℓ Y} → ℝ)

/-- `Gal(E/K)`-invariant orbifold Néron–Severi space `N¹_orb(𝒳)_ℝ ≅ (ℝ^R)^G ⊕ (ℝ^{Box*(𝚺, ℓ)})^G`
when `T` is `K`-anisotropic (`(M_ℝ)^G = 0`; Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026),
§9.1; `arXiv:2508.20434v2`, §3 & Corollary 7.8). -/
def OrbifoldNeronSeveriSpace {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) :
    Submodule ℝ (GeometricOrbifoldDivSpace fan ℓ) where
  carrier :=
    {D |
      (∀ (σ : Gal(E/K)) (i : R), D.1 (fan.rayAct σ i) = D.1 i) ∧
      letI : MulAction Gal(E/K) (BoxElem fan ℓ) := boxMulAction fan ℓ
      ∀ (σ : Gal(E/K)) (Y : {Y : BoxElem fan ℓ // IsTwistedBoxElem fan ℓ Y})
        (hσY : IsTwistedBoxElem fan ℓ (σ • Y.1)),
        D.2 ⟨σ • Y.1, hσY⟩ = D.2 Y}
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨fun σ i => by simp [h₁.1 σ i, h₂.1 σ i],
     fun σ Y hσY => by simp [h₁.2 σ Y hσY, h₂.2 σ Y hσY]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' r {D} h :=
    ⟨fun σ i => by simp [h.1 σ i], fun σ Y hσY => by simp [h.2 σ Y hσY]⟩

/-- Darda–Yasuda's orbifold pseudo-effective cone `Eff̄_orb(𝒳) ⊂ N¹_orb(𝒳)_ℝ` generated by
`v_i = [E_i] - ∑_{Y ∈ Box*} a_i(Y) u_Y` (`i ∈ R`) and `u_Y` (`Y ∈ Box*`), equivalently cut out by
the dual nef inequalities `⟨Ξ_i, D⟩ = D_1(i) ≥ 0` and
`⟨Ξ_Y, D⟩ = D_2(Y) + ∑_{i ∈ R} a_i(Y) D_1(i) ≥ 0`
(Darda–Yasuda, `arXiv:2508.20434v2`, Theorem 1.1 & Corollary 7.8). -/
def OrbifoldEffCone {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) :
    Set (OrbifoldNeronSeveriSpace fan ℓ) :=
  {D | (∀ i : R, 0 ≤ D.1.1 i) ∧
    ∀ Y : {Y : BoxElem fan ℓ // IsTwistedBoxElem fan ℓ Y},
      0 ≤ D.1.2 Y + ∑ i : R, (stackyCoordRat fan Y.1.1.1 i : ℝ) * D.1.1 i}

/-- Class `[L_c] = [(ω_𝒳⁻¹, c)] = ∑_{i ∈ R} [E_i] + ∑_{Y ∈ Box*} c(Y) u_Y ∈ N¹_orb(𝒳)_ℝ` of an
adequate raised anticanonical bundle. -/
def orbifoldRaisedAnticanonicalClass {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ)
    {c : BoxElem fan ℓ → ℝ} (hc : IsAdequateRaisingFunction fan ℓ c) :
    OrbifoldNeronSeveriSpace fan ℓ :=
  ⟨(fun _ => 1, fun Y => c Y.1),
    ⟨fun _ _ => rfl, fun σ Y _ => hc.galois_invariant σ Y.1⟩⟩

/-- Orbifold anticanonical class `[K_{𝒳, orb}⁻¹] = ∑_{i ∈ R} [E_i] + ∑_{Y ∈ Box*} (1 - age(Y)) u_Y`
in `N¹_orb(𝒳)_ℝ` (Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), §9.1–§9.2). -/
def orbifoldAnticanonicalClass {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) :
    OrbifoldNeronSeveriSpace fan ℓ :=
  ⟨(fun _ => 1, fun Y => 1 - (boxAge fan Y.1 : ℝ)),
    ⟨fun _ _ => rfl, fun σ Y _ => by
      have h := boxAge_galois fan σ Y.1
      change 1 - (boxAge fan (letI := boxMulAction fan ℓ; σ • Y.1) : ℝ) = _
      rw [h]⟩⟩

end TruthMines.NonsplitToricStackManin
