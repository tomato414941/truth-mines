# Stacky Batyrev–Manin Asymptotics for Non-Split Anisotropic Toric Deligne–Mumford Stacks and Canonical-Quotient Fano Toric Varieties

Let $E / K$ be a finite Galois extension of number fields with Galois group
$G = \operatorname{Gal}(E/K)$, let $T$ be a positive-dimensional $K$-anisotropic algebraic torus
split by $E$ with character lattice $M = X^*(T_E)$ ($M^G = \{0\}$, [`IsAnisotropicTorus`](../AnisotropicToricMPoints/Defs.lean))
and cocharacter lattice $N_{\mathrm{rig}} = \operatorname{Hom}_{\mathbb{Z}}(M, \mathbb{Z})$, and let
$\boldsymbol{\Sigma} = \bigl(N_{\mathrm{rig}}, \Sigma, (b_i, \beta_{\mathrm{tor}}(i))_{i \in R}\bigr)$
be a complete $G$-equivariant simplicial stacky fan ([`SimplicialStackyFan`](Defs.lean)) equipped
with a finite diagonalizable generic stabilizer group scheme
$\mathcal{G} = \prod_{j \in J_{\mathrm{stab}}} \boldsymbol{\mu}_{\ell_j, K}$ ($\ell_j \ge 1$). Over
$E$, $(\boldsymbol{\Sigma}, \mathcal{G})$ defines a smooth proper tame toric Deligne–Mumford stack
$\mathcal{X}_E$ (Borisov–Chen–Smith, *J. Amer. Math. Soc.* **18** (2005), 193–215;
Fantechi–Mann–Nironi, *J. Reine Angew. Math.* **648** (2010), 201–244) with open dense stacky torus
$\mathcal{T}_E \cong T_E \times_E \prod_{j \in J_{\mathrm{stab}}} B\boldsymbol{\mu}_{\ell_j, E}$.
Whenever every cone-orbit subfan $G \cdot \sigma$ of the coarse simplicial fan $\Sigma$ is
quasi-projective (Huruguen, *J. Algebra* **340** (2011), 245–270, Theorem 1.22; automatic whenever
the coarse moduli toric variety $X_{\Sigma, E}$ is projective, in particular whenever
$\omega_{\mathcal{X}}^{-1}$ is ample), $\mathcal{X}_E$ descends effectively to a non-split toric
Deligne–Mumford stack $\mathcal{X}$ over $K$ whose open stacky torus has isomorphism classes of
$K$-rational points

$$
\mathcal{T}(K) \cong T(K) \times \prod_{j \in J_{\mathrm{stab}}} K^\times / (K^\times)^{\ell_j}
\qquad (\text{Hilbert's Theorem 90: } H^1_{\mathrm{fppf}}(K, \boldsymbol{\mu}_\ell) \cong K^\times / (K^\times)^\ell)
$$

([`StackyTorusPoint`](Defs.lean)).

## Background and External Problems Addressed

In *The Batyrev–Manin conjecture for DM stacks* (*J. Eur. Math. Soc.* **28** (2026), 2351–2400,
Conjectures 5.6, 7.6, & 9.10; cf. Ellenberg–Satriano–Zureick-Brown, *Forum Math. Sigma* **11**
(2023), e14, Conjecture 4.14) and *The Manin conjecture for toric stacks* (`arXiv:2311.02012`,
Nov 2023), Ratko Darda and Takehiko Yasuda formulated a stacky analogue of the Batyrev–Manin
conjecture for raised line bundles $(L, c)$, where $c$ weights non-archimedean local points
according to the geometric connected components $\pi_0(\mathcal{J}_0 \mathcal{X}_E)$ of the
rigidified cyclotomic inertia stack $\mathcal{J}_0 \mathcal{X}$. For a toric stack
$\mathcal{X}(\boldsymbol{\Sigma}, \mathcal{G})$, $\pi_0(\mathcal{J}_0 \mathcal{X}_E)$ is indexed by
the finite box set

$$
\operatorname{Box}(\boldsymbol{\Sigma}, \ell)
= \operatorname{Box}_{\mathrm{rig}}(\boldsymbol{\Sigma}) \times \prod_{j \in J_{\mathrm{stab}}} (\mathbb{Z} / \ell_j \mathbb{Z})
$$

([`BoxElem`](Defs.lean), where each cyclotomic classifying stack $B\boldsymbol{\mu}_{\ell_j, K}$ has
$\pi_0(\mathcal{J}_0 B\boldsymbol{\mu}_{\ell_j, K}) \cong \mathbb{Z} / \ell_j \mathbb{Z}$ with
trivial $\operatorname{Gal}(\overline{K}/K)$-action and $\operatorname{age} \equiv 0$, in contrast
to constant-group gerbes $B(\mathbb{Z} / \ell_j \mathbb{Z})$; Darda–Yasuda, *J. Eur. Math. Soc.*
**28** (2026), Example 2.15, p. 2359).

For the nef stacky anticanonical bundle $\omega_{\mathcal{X}}^{-1} = \sum_{i \in R} E_i$ and any
$G$-invariant **adequate** real raising function $c : \operatorname{Box}(\boldsymbol{\Sigma}, \ell) \to \mathbb{R}$
([`IsAdequateRaisingFunction`](Defs.lean): $c(0, 0) = 0$ on the untwisted sector and
$\operatorname{age}(Y) + c(Y) \ge 1$ on $\operatorname{Box}^*(\boldsymbol{\Sigma}, \ell) = \operatorname{Box}(\boldsymbol{\Sigma}, \ell) \setminus \{(0, 0)\}$),
Darda–Yasuda's Conjecture 5.6 & Conjecture 9.10 predict Fujita invariant $a = 1$ and logarithmic
exponent

$$
b\bigl(K, \mathcal{X}, (\omega_{\mathcal{X}}^{-1}, c)\bigr)
= \rho(\mathcal{X}) + j_c(\mathcal{X})
= \#(R / G) + \#\bigl\{\mathcal{O} \in \operatorname{Box}^*(\boldsymbol{\Sigma}, \ell) / G : \operatorname{age}(\mathcal{O}) + c(\mathcal{O}) = 1\bigr\}
$$

([`dardaYasudaLogExponent`](Defs.lean)).

* **Open directions in Darda–Yasuda (`arXiv:2311.02012`, §1.3, p. 3) and comparison with
  Bongiorno (2025–2026):** Darda and Yasuda proved their conjecture only for **split** toric stacks
  ($T = \mathbb{G}_m^d$) and only for the specific orbifold anticanonical raising function
  $c = 1 - \operatorname{age}$ (`arXiv:2311.02012`, Theorem 1.3.1 / Corollary 4.4.5), explicitly
  posing extensions to **non-split toric stacks** and to **general raised line bundles** as open
  problems (`arXiv:2311.02012`, §1.3, p. 3). Subsequent torsor-parametrization work by Nicolas
  Bongiorno (`arXiv:2510.22325v3`, June 2026, p. 2; `arXiv:2603.13938`, March 2026) likewise treats
  **split** toric stacks over $\mathbb{Q}$ with respect to the orbifold anticanonical / multi-height
  distribution. Whenever $c \not\equiv 0$ (including $K_{\mathcal{X}, \mathrm{orb}}^{-1}$ with
  $c = 1 - \operatorname{age}$ and general real raising functions) or $J_{\mathrm{stab}} \ne \emptyset$
  (cyclotomic generic stabilizer gerbes $B\mathcal{G}$ with infinite Kummer points
  $\prod_j K^\times / (K^\times)^{\ell_j}$), the stacky height depends modulo $D_\tau \mathbb{Z}$
  and $\ell_j \mathbb{Z}$ on the $v$-adic twisted sector $\psi_v(x) \in \operatorname{Box}(\boldsymbol{\Sigma}, \ell) / G$
  and **cannot** be pulled back to a line-bundle height on any variety resolution; thus the
  leading-order asymptotic itself is new across all non-split $K$-anisotropic toric stacks, general
  adequate raising functions $c$, and arbitrary number fields $K$.
* **Coarse canonical-quotient specialization ($c \equiv 0$, $J_{\mathrm{stab}} = \emptyset$) —
  Yasuda's Conjecture 7.6 (*J. Eur. Math. Soc.* **28** (2026), p. 2376) and comparison with
  Batyrev–Tschinkel (1995/1998):** When $J_{\mathrm{stab}} = \emptyset$ and $\boldsymbol{\Sigma}$ is
  a canonical stacky fan ([`IsCanonicalStackyFan`](Defs.lean): primitive ray generators
  $b_i \in N_{\mathrm{rig}}$ so there is no divisor root-stack ramification, and Reid–Tai canonical
  singularity bound $\operatorname{age}(y) \ge 1$ on $\operatorname{Box}_{\mathrm{rig}}^*(\boldsymbol{\Sigma})$),
  $\mathcal{X}_{\mathrm{can}} \to X_\Sigma$ is the crepant canonical orbifold stack over the
  singular $K$-anisotropic Fano/weak-Fano toric variety $X_\Sigma$ with canonical quotient
  singularities. Taking the trivial raising function $c \equiv 0$ eliminates all $S$-dependence from
  the height and specializes Conjecture 5.6 to **Yasuda's Conjecture 7.6** on $T(K) = (X_\Sigma \setminus D_\Sigma)(K)$,
  with $b = \operatorname{rank}\operatorname{Pic}(X_\Sigma) + \delta(K, X_\Sigma)$ where
  $\delta(K, X_\Sigma) = \#\{\mathcal{O} \in \operatorname{Box}_{\mathrm{rig}}^*(\boldsymbol{\Sigma}) / G : \operatorname{age}(\mathcal{O}) = 1\}$
  ([`canonicalJuniorOrbitCount`](Defs.lean)). In this $c \equiv 0$, $J_{\mathrm{stab}} = \emptyset$
  coarse-moduli case, pulling back $-K_{X_\Sigma}$ along a $G$-equivariant smooth toric resolution
  $\pi : \widetilde{X}_{\widetilde{\Sigma}} \to X_\Sigma$ already yields the **leading-order
  $(1 + o(1))$ asymptotic** from Batyrev–Tschinkel's general line-bundle theorem on smooth
  anisotropic toric varieties (*Duke Math. J.* **79** (1995), 59–106, Theorems 4.3.2–4.3.3; *J.
  Algebraic Geom.* **7** (1998), 15–53; cf. Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026),
  Example 7.9); here [`nonsplit_canonical_toric_yasuda_power_saving`](Main.lean) provides a direct
  resolution-free stacky derivation on the singular fan $\Sigma$ via $\operatorname{Box}_{\mathrm{rig}}(\boldsymbol{\Sigma})$
  and upgrades Batyrev–Tschinkel's $(1 + o(1))$ asymptotic to a full log-polynomial main term
  $B P(\log B)$ with power-saving remainder $O(B^{1 - \delta})$.

## Formalization Boundary and Scope

* **Formalized directly in Lean 4:**
  The combinatorial stacky fan datum [`SimplicialStackyFan`](Defs.lean) with arbitrary cone indices
  $D_\tau \ge 1$, cone-independent rational coordinates [`stackyCoordRat`](Defs.lean) and finite box
  types [`BoxRig`](Defs.lean) / [`BoxElem`](Defs.lean), the Darda–Yasuda box-plus-cone sector map
  [`localTwistedSector`](Defs.lean) (allowing non-trivial banded $\mathcal{G}$-gerbes via
  $G$-invariant `torRayGen`), stacky torus points [`StackyTorusPoint`](Defs.lean), raised stacky
  heights [`stackyRaisedHeight`](Defs.lean), adequate raising functions
  [`IsAdequateRaisingFunction`](Defs.lean) (allowing $c(Y) < 0$ when $\operatorname{age}(Y) > 1$),
  the orbifold pseudo-effective cone [`OrbifoldEffCone`](Defs.lean) and its $(a, b)$ identification
  ([`nonsplit_toric_stack_effective_cone_exponents`](Main.lean)), unconditional power-saving
  log-polynomial asymptotics $B P(\log B) + O(B^{1 - \delta})$ on $\mathcal{T}(K)$
  ([`nonsplit_toric_stack_manin_power_saving`](Main.lean),
  [`nonsplit_toric_stack_orbifold_anticanonical_power_saving`](Main.lean),
  [`nonsplit_canonical_toric_yasuda_power_saving`](Main.lean)), and a constructive $3$-dimensional
  non-split projective canonical Fano witness over $\mathbb{Q}(\zeta_5)$
  ([`nonsplit_canonical_p3_cyclotomic5_stacky_hierarchy_witness`](Main.lean)).
* **Scope boundaries (outside this package):**
  Points are counted on the open dense stacky torus $\mathcal{T}(K)$ (corresponding to the thin
  boundary complement $Z = (\mathcal{X} \setminus \mathcal{T})(K)$ under effective Galois descent);
  the leading constant $\operatorname{lc}(P) > 0$ and power-saving exponent $\delta > 0$ are proved
  existentially (leaving Darda–Yasuda's §5.4 Peyre-type stacky Tamagawa constant formula outside
  scope); we treat $K$-anisotropic tori ($M^G = \{0\}$), the anticanonical base divisor
  $\omega_{\mathcal{X}}^{-1}$ ($a = 1$) with arbitrary adequate raising functions $c$, and
  diagonalizable cyclotomic generic stabilizers $\mathcal{G} = \prod_j \boldsymbol{\mu}_{\ell_j, K}$.
* **Distinction from [`TruthMines.AnisotropicToricMPoints`](../AnisotropicToricMPoints/README.md):**
  `AnisotropicToricMPoints` treats only **smooth** (regular, $D_\tau = 1$) toric fans with integral
  divisorial multiplicity constraints $M_{\mathrm{mult}} \subseteq \mathbb{N}^R$ (Moerman's
  $\mathcal{M}$-points). When $D_\tau = 1$ and $b_i$ are primitive, $\operatorname{Box}_{\mathrm{rig}}^*(\boldsymbol{\Sigma}) = \emptyset$;
  thus `AnisotropicToricMPoints` cannot model singular simplicial fans ($D_\tau \ge 2$) with
  codimension-$\ge 2$ quotient singularities (Yasuda's Conjecture 7.6), real-valued raising
  functions $c : \operatorname{Box}(\boldsymbol{\Sigma}, \ell) \to \mathbb{R}$ (which take negative
  values such as $c = 1 - \operatorname{age} = -1/2$ on $\operatorname{age} = 3/2$ sectors), or
  generic stabilizer gerbes $B\mathcal{G}$ (where $K^\times / (K^\times)^{\ell_j}$ has infinite
  $K$-points and class-group cokernel).

## Main Theorems (`Main.lean`)

* [`nonsplit_toric_stack_manin_power_saving`](Main.lean) (and ratio corollary
  [`nonsplit_toric_stack_manin_asymptotic`](Main.lean)): proves
  $\operatorname{rank}\operatorname{Pic}(\mathcal{X}) = \#(R / G)$, Northcott finiteness of
  $H_{(\omega_{\mathcal{X}}^{-1}, c), S}$ on $\mathcal{T}(K)$, and
  $\bigl|N(\mathcal{T}(K), H_{(\omega_{\mathcal{X}}^{-1}, c), S}, B) - B P(\log B)\bigr| \le C B^{1 - \delta}$
  for all $B \ge 2$, with $\deg P = \rho(\mathcal{X}) + j_c(\mathcal{X}) - 1$ and
  $\operatorname{lc}(P) > 0$.
* [`nonsplit_toric_stack_orbifold_anticanonical_power_saving`](Main.lean): specializes to
  $K_{\mathcal{X}, \mathrm{orb}}^{-1} = (\omega_{\mathcal{X}}^{-1}, 1 - \operatorname{age})$,
  proving $b = \rho(\mathcal{X}) + \#\pi_0^*(\mathcal{J}_0 \mathcal{X})$.
* [`nonsplit_canonical_toric_yasuda_power_saving`](Main.lean): specializes to $c \equiv 0$ and
  $J_{\mathrm{stab}} = \emptyset$ on canonical-quotient Fano/weak-Fano toric varieties (Yasuda's
  Conjecture 7.6, zero $S$-dependence), giving a resolution-free proof with
  $b = \operatorname{rank}\operatorname{Pic}(X_\Sigma) + \delta(K, X_\Sigma)$ and upgrading the
  $(1 + o(1))$ smooth-resolution asymptotic of Batyrev–Tschinkel (1995/1998) to
  $B P(\log B) + O(B^{1 - \delta})$.
* [`nonsplit_toric_stack_effective_cone_exponents`](Main.lean): proves Darda–Yasuda's orbifold
  pseudo-effective cone $(a, b)$ identification ($a = 1$ and supporting-face codimension
  $\rho(\mathcal{X}) + j_c(\mathcal{X})$ on [`OrbifoldEffCone`](Defs.lean)).
* [`nonsplit_canonical_p3_cyclotomic5_stacky_hierarchy_witness`](Main.lean): constructs an explicit
  $3$-dimensional non-split projective canonical Fano toric variety $X_\Sigma$ over $\mathbb{Q}$
  split by $E = \mathbb{Q}(\zeta_5)$ ($G \cong \mathbb{Z}/4\mathbb{Z}$, index-$4$ sublattice
  $M \subset \mathbb{Z}^4$) having $1$ quadratic $G$-orbit of $\operatorname{age} = 1$ junior
  sectors and $2$ quartic $G$-orbits of $\operatorname{age} = 3/2$ senior sectors, proving the
  strict four-way logarithmic exponent hierarchy
  $$1 = \operatorname{rank}\operatorname{Pic}(X_\Sigma) < 2 = b_{\mathrm{Yasuda}}(X_\Sigma, -K_{X_\Sigma}) < 4 = b_{\mathrm{DY}}(\mathcal{X}_{\mathrm{rig}}, K_{\mathcal{X}_{\mathrm{rig}}, \mathrm{orb}}^{-1}) < 8 = b_{\mathrm{DY}}(\mathcal{X}_{\mathrm{rig}} \times B\boldsymbol{\mu}_2, K_{\mathcal{X}', \mathrm{orb}}^{-1}).$$

## Proof Architecture and Per-File Map

| Module | Paper / Analytic Step | Primary Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Defs.lean) | Simplicial stacky fan, cone-independent coordinates, finite `Box(𝚺, ℓ)`, box-plus-cone sector map, raised height, orbifold effective cone | `SimplicialStackyFan`, `BoxElem`, `localTwistedSector`, `stackyRaisedHeight`, `dardaYasudaLogExponent`, `IsCanonicalStackyFan`, `OrbifoldEffCone` |
| [`StackyTorusAdeles.lean`](StackyTorusAdeles.lean) | Basis-driven spherical quotient `V_∞ × D_fin`, Kummer unit/class-group finiteness of `B𝒢(K) → ⨁_v G_tor`, stacky Northcott finiteness, quasi-submultiplicative Poisson + finite class-character decomposition | `finite_stackyRaisedHeight_le`, `finite_ker_kummerToDisc`, `finite_coker_kummerToDisc`, `stacky_toric_poisson_zeta` |
| [`ArchimedeanStackyTransform.lean`](ArchimedeanStackyTransform.lean) | Simplicial cone Laplace transform on `V_∞` with index-`D_τ` scaling, rapid vertical decay, box majorant summability | `stackyArchGlobalTransform`, `summable_weighted_stackyArchGlobalTransform`, `exists_box_majorant_stackyArchGlobalTransform` |
| [`UnramifiedStackyEuler.lean`](UnramifiedStackyEuler.lean) | Darda–Yasuda box-plus-cone local Euler factorization over `(R / G) ⊔ (Box_c^jun / G)`, unramified class-group `SphericalGrossenchar` twist, squarefree-monoid residue positivity at `s = 1` | `stacky_toric_zeta_meromorphic_regularization` |
| [`StackyPerronTauberian.lean`](StackyPerronTauberian.lean) | `(|Ω_K^∞| + 2)`-fold smoothed Perron contour shift across order-`b` pole and adaptive first-difference unsmoothing | `stacky_toric_tauberian_power_saving` |
| [`Main.lean`](Main.lean) | `ρ(𝒳) = #(R / G)`, orbifold effective-cone `(a, b)` theorem, general & `K_orb⁻¹` & Yasuda Conjecture 7.6 theorems, `ℚ(ζ_5)` `1 < 2 < 4 < 8` witness | `nonsplit_toric_stack_manin_power_saving`, `nonsplit_toric_stack_orbifold_anticanonical_power_saving`, `nonsplit_canonical_toric_yasuda_power_saving`, `nonsplit_toric_stack_effective_cone_exponents`, `nonsplit_canonical_p3_cyclotomic5_stacky_hierarchy_witness` |
