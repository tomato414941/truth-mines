module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Algebraic Pseudo-Solutions, Search Trees, and PHP Restrictions

Definitions matching Jan Krajíček:
1. *Extended Nullstellensatz proof systems*, Proceedings of the American Mathematical Society
   152(11) (2024), 4881–4892 (`arXiv:2301.10617v3`), Sections 3–4 (Definition 3.1, Problem 3.5,
   Definition 4.2, Problem 4.4).
2. *Pseudo-solutions of polynomial systems and the lower bound problem for $\mathrm{AC}^0[p]$-Frege
   systems* (`arXiv:2609.35927v2`, September 2026), Sections 1, 3–6 (Definition 3.1,
   Definition 4.3, Section 5 path error and $\chi(P, \rho)$, Theorem 6.1).
-/

set_option autoImplicit false

public section

namespace TruthMines.PHPPseudoSolutions

open scoped BigOperators Classical

/-- Variables $x_{ij}$ of the negated pigeonhole principle $\neg\mathcal{PHP}_n$:
pigeons $i \in [n + 1]$ and holes $j \in [n]$. -/
abbrev PHPVar (n : ℕ) : Type :=
  Fin (n + 1) × Fin n

/-- The $\mathbb{F}_p$-subspace $\mathbb{F}_p^{\le d}[V]$ of polynomials of total degree at most `d`. -/
@[expose] noncomputable def lowDegSubmodule (V : Type) (p d : ℕ) :
    Submodule (ZMod p) (MvPolynomial V (ZMod p)) where
  carrier := { g : MvPolynomial V (ZMod p) | g.totalDegree ≤ d }
  add_mem' {g h} hg hh := (MvPolynomial.totalDegree_add g h).trans (max_le hg hh)
  zero_mem' := by simp
  smul_mem' c {g} hg := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul (MvPolynomial.C c) g).trans ?_
    simpa [MvPolynomial.totalDegree_C] using hg

/-- Polynomials over $\mathbb{F}_p$ (`ZMod p`) in variables `V` of total degree at most `d`,
denoting Krajíček's vector space $\mathbb{F}_p^{\le d}[V]$ ($S(n, d)$ when $V = \mathrm{PHPVar}\,n$). -/
abbrev LowDegPoly (V : Type) (p d : ℕ) : Type :=
  lowDegSubmodule V p d

/-- Monomials in variables `V` of total degree at most `d`. -/
abbrev BoundedMonom (V : Type) (d : ℕ) : Type :=
  { m : V →₀ ℕ // (m.sum fun _ e => e) ≤ d }

private lemma single_le_finsupp_sum {V : Type} (m : V →₀ ℕ) (v : V) :
    m v ≤ m.sum (fun _ e => e) := by
  by_cases hv : v ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
  · rw [Finsupp.notMem_support_iff.mp hv]
    exact Nat.zero_le _

instance boundedMonom_finite (V : Type) [Finite V] (d : ℕ) : Finite (BoundedMonom V d) := by
  refine Finite.of_injective
    (fun (m : BoundedMonom V d) (v : V) =>
      (⟨m.1 v, Nat.lt_succ_of_le ((single_le_finsupp_sum m.1 v).trans m.2)⟩ : Fin (d + 1))) ?_
  intro m₁ m₂ h
  ext v
  exact Fin.mk.inj (congrFun h v)

instance lowDegPoly_finite (V : Type) [Finite V] (p d : ℕ) [NeZero p] :
    Finite (LowDegPoly V p d) := by
  refine Finite.of_injective
    (fun (g : LowDegPoly V p d) (m : BoundedMonom V d) => g.1.coeff m.1) ?_
  intro g₁ g₂ h
  ext m
  by_cases hm : (m.sum fun _ e => e) ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have h1 : m ∉ g₁.1.support := fun hmem =>
      hm ((MvPolynomial.le_totalDegree hmem).trans g₁.2)
    have h2 : m ∉ g₂.1.support := fun hmem =>
      hm ((MvPolynomial.le_totalDegree hmem).trans g₂.2)
    rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

noncomputable instance lowDegPoly_fintype (V : Type) [Finite V] (p d : ℕ) [NeZero p] :
    Fintype (LowDegPoly V p d) :=
  Fintype.ofFinite _

/-- Constant polynomial $a \in \mathbb{F}_p$ inside $\mathbb{F}_p^{\le d}[V]$. -/
noncomputable def constLowDeg {V : Type} {p d : ℕ} (a : ZMod p) : LowDegPoly V p d :=
  ⟨MvPolynomial.C a, by
    show (MvPolynomial.C a).totalDegree ≤ d
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le d⟩

/-- A degree-$d$ $\mathcal{F}$-design $\omega : \mathbb{F}_p^{\le d}[V] \to \mathbb{F}_p$
(Krajíček, *Proc. AMS* 2024, Section 3 & `arXiv:2609.35927v2`, Definition 3.1(1)–(2)):
1. $\omega(a) = a$ for all $a \in \mathbb{F}_p$,
2. $\omega(g + h) = \omega(g) + \omega(h)$ for all $g, h \in \mathbb{F}_p^{\le d}[V]$,
3. $\omega(f g) = 0$ whenever $f \in \mathcal{F}$, $g \in \mathbb{F}_p^{\le d}[V]$, and $\deg(f g) \le d$. -/
structure IsDesign {V : Type} {p : ℕ} (F : Set (MvPolynomial V (ZMod p))) (d : ℕ)
    (ω : LowDegPoly V p d → ZMod p) : Prop where
  map_const : ∀ a : ZMod p, ω (constLowDeg a) = a
  map_add : ∀ g h : LowDegPoly V p d, ω (g + h) = ω g + ω h
  map_axiom_mul : ∀ f ∈ F, ∀ g : LowDegPoly V p d,
    ∀ hfg : (f * g.1).totalDegree ≤ d, ω ⟨f * g.1, hfg⟩ = 0

/-- A conflict pair $(g, g') \in (\mathbb{F}_p^{\le d}[V])^2$ for $\omega$:
$\deg(g g') \le d$ and $\omega(g) \cdot \omega(g') \ne \omega(g g')$
(Krajíček, *Proc. AMS* 2024, Section 3 & `arXiv:2609.35927v2`, Section 3). -/
def IsConflictPair {V : Type} {p d : ℕ} (ω : LowDegPoly V p d → ZMod p)
    (pair : LowDegPoly V p d × LowDegPoly V p d) : Prop :=
  ∃ h : (pair.1.1 * pair.2.1).totalDegree ≤ d,
    ω pair.1 * ω pair.2 ≠ ω ⟨pair.1.1 * pair.2.1, h⟩

/-- A $p$-ary algebraic search tree querying polynomials in $\mathbb{F}_p^{\le d}[V]$ with leaf
labels in `α` (Krajíček, *Proc. AMS* 2024, Section 3). -/
inductive SearchTree (V : Type) (p d : ℕ) (α : Type) : Type
  | leaf (label : α) : SearchTree V p d α
  | node (query : LowDegPoly V p d) (branch : ZMod p → SearchTree V p d α) : SearchTree V p d α

namespace SearchTree

/-- Maximum root-to-leaf edge count of a $p$-ary search tree. -/
def height {V : Type} {p d : ℕ} [NeZero p] {α : Type} : SearchTree V p d α → ℕ
  | leaf _ => 0
  | node _ br => 1 + Finset.univ.sup (fun a : ZMod p => (br a).height)

/-- Predicate stating that every root-to-leaf path in `T` has exact length `e`
(the uniform-path condition of Krajíček `arXiv:2609.35927v2`, Lemma 5.2 & Theorem 6.1). -/
def IsUniformDepth {V : Type} {p d : ℕ} {α : Type} : SearchTree V p d α → ℕ → Prop
  | leaf _, e => e = 0
  | node _ _, 0 => False
  | node _ br, e + 1 => ∀ a : ZMod p, (br a).IsUniformDepth e

/-- Evaluation $T(\omega)$ of a search tree on a map $\omega : \mathbb{F}_p^{\le d}[V] \to \mathbb{F}_p$. -/
def eval {V : Type} {p d : ℕ} {α : Type} (T : SearchTree V p d α)
    (ω : LowDegPoly V p d → ZMod p) : α :=
  match T with
  | leaf x => x
  | node q br => (br (ω q)).eval ω

/-- Leaf label $\mathrm{lab}(P)$ reached along edge-label sequence `P : List (ZMod p)`. -/
def pathLabel {V : Type} {p d : ℕ} {α : Type} :
    SearchTree V p d α → List (ZMod p) → α
  | leaf x, _ => x
  | node _ br, [] => (br 0).pathLabel []
  | node _ br, a :: rest => (br a).pathLabel rest

/-- Set of path equations $A(P) = \{ g - a \}$ queried along edge-label sequence `P`
(Krajíček `arXiv:2609.35927v2`, Section 5). -/
noncomputable def pathEquations {V : Type} {p d : ℕ} {α : Type} :
    SearchTree V p d α → List (ZMod p) → Set (LowDegPoly V p d)
  | leaf _, _ => ∅
  | node _ _, [] => ∅
  | node q br, a :: rest =>
      insert (q - constLowDeg a) ((br a).pathEquations rest)

end SearchTree

/-- Uniform set-distribution conflict-pair failure probability
$\mathrm{Prob}_{\omega \in \Omega}[T(\omega)\text{ is not a conflict pair for }\omega]$
(`arXiv:2301.10617v3`, Definition 3.1 & Problem 4.4). -/
noncomputable def conflictFailProb {V : Type} [Finite V] {p d : ℕ} [NeZero p]
    (Ω : Finset (LowDegPoly V p d → ZMod p))
    (T : SearchTree V p d (LowDegPoly V p d × LowDegPoly V p d)) : ℚ :=
  ((Ω.filter (fun ω => ¬ IsConflictPair ω (T.eval ω))).card : ℚ) / (Ω.card : ℚ)

/-- A $(d, e, \gamma)$-pseudo-solution of $\mathcal{F}$ (Krajíček, *Proc. AMS* 2024, Definition 3.1 &
`arXiv:2609.35927v2`, Definition 3.1): a nonempty finite set $\Omega$ of degree-$d$ $\mathcal{F}$-designs
such that every $(d, e)$-tree fails to find a conflict pair with uniform probability at least $\gamma$. -/
def IsPseudoSolution {V : Type} [Finite V] {p : ℕ} [NeZero p]
    (F : Set (MvPolynomial V (ZMod p))) (d e : ℕ) (γ : ℚ)
    (Ω : Finset (LowDegPoly V p d → ZMod p)) : Prop :=
  Ω.Nonempty ∧
  (∀ ω ∈ Ω, IsDesign F d ω) ∧
  ∀ T : SearchTree V p d (LowDegPoly V p d × LowDegPoly V p d),
    T.height ≤ e → γ ≤ conflictFailProb Ω T

/-- Restriction of a map $\omega : \mathbb{F}_p^{\le d}[V] \to \mathbb{F}_p$ to lower degree $d_0 \le d$. -/
def restrictDesignDegree {V : Type} {p d₀ d : ℕ} (hd : d₀ ≤ d)
    (ω : LowDegPoly V p d → ZMod p) : LowDegPoly V p d₀ → ZMod p :=
  fun g => ω ⟨g.1, g.2.trans hd⟩

/-- Negated pigeonhole polynomial system $\neg\mathcal{PHP}$ over arbitrary finite pigeon type `P`
and hole type `H` (Krajíček `arXiv:2609.35927v2`, Section 1 & Section 4):
- $x_{i_1 j} x_{i_2 j}$ for $i_1 \ne i_2 \in P$, $j \in H$;
- $x_{i j_1} x_{i j_2}$ for $i \in P$, $j_1 \ne j_2 \in H$;
- $1 - \sum_{j \in H} x_{i j}$ for $i \in P$;
- $x_{i j}^2 - x_{i j}$ for $(i, j) \in P \times H$. -/
def negPHPSystemOn (P H : Type) [Fintype H] (p : ℕ) :
    Set (MvPolynomial (P × H) (ZMod p)) :=
  { f | ∃ i₁ i₂ : P, ∃ j : H, i₁ ≠ i₂ ∧ f = MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j) } ∪
  { f | ∃ i : P, ∃ j₁ j₂ : H, j₁ ≠ j₂ ∧ f = MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂) } ∪
  { f | ∃ i : P, f = 1 - ∑ j : H, MvPolynomial.X (i, j) } ∪
  { f | ∃ v : P × H, f = MvPolynomial.X v ^ 2 - MvPolynomial.X v }

/-- The standard negated pigeonhole system $\neg\mathcal{PHP}_n$ on $[n + 1]$ pigeons and $[n]$ holes. -/
def negPHPSystem (n p : ℕ) : Set (MvPolynomial (PHPVar n) (ZMod p)) :=
  negPHPSystemOn (Fin (n + 1)) (Fin n) p

/-- Low-degree PC/NS subspace $V_{P, H}(d) = \mathsf{Span}\{ f g \mid f \in \neg\mathcal{PHP}_{P, H},\;
g \in \mathbb{F}_p^{\le d},\; \deg(f g) \le d \}$ inside $\mathbb{F}_p^{\le d}[P \times H]$
(Krajíček `arXiv:2609.35927v2`, Section 4). -/
noncomputable def phpIdealSubspace (P H : Type) [Fintype H] (p d : ℕ) :
    Submodule (ZMod p) (LowDegPoly (P × H) p d) :=
  Submodule.span (ZMod p)
    { q : LowDegPoly (P × H) p d |
      ∃ f ∈ negPHPSystemOn P H p, ∃ g : LowDegPoly (P × H) p d, q.1 = f * g.1 }

/-- A partial injective restriction $\rho : \subseteq [n + 1] \to [n]$
(Krajíček, *Proc. AMS* 2024, Section 4 & `arXiv:2609.35927v2`, Section 4). -/
@[ext]
structure PHPRestriction (n : ℕ) : Type where
  assign : Fin (n + 1) → Option (Fin n)
  inj : ∀ i₁ i₂ : Fin (n + 1), ∀ j : Fin n,
    assign i₁ = some j → assign i₂ = some j → i₁ = i₂
  deriving DecidableEq

instance phpRestriction_finite (n : ℕ) : Finite (PHPRestriction n) :=
  Finite.of_injective PHPRestriction.assign (fun _ _ h => PHPRestriction.ext h)

noncomputable instance phpRestriction_fintype (n : ℕ) : Fintype (PHPRestriction n) :=
  Fintype.ofFinite _

namespace PHPRestriction

/-- Unassigned pigeons $D^\rho = [n + 1] \setminus \mathrm{dom}(\rho)$. -/
def unassignedPigeons {n : ℕ} (ρ : PHPRestriction n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => ρ.assign i = none)

/-- Unassigned holes $R^\rho = [n] \setminus \mathrm{rng}(\rho)$. -/
def unassignedHoles {n : ℕ} (ρ : PHPRestriction n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ∀ i : Fin (n + 1), ρ.assign i ≠ some j)

/-- Number of remaining holes $n_\rho = |R^\rho| = n - |\rho|$. -/
def nRho {n : ℕ} (ρ : PHPRestriction n) : ℕ :=
  ρ.unassignedHoles.card

/-- Unassigned variable type $D^\rho \times R^\rho$ of the restricted system $(\neg\mathcal{PHP}_n)^\rho$. -/
abbrev RestrictedVar {n : ℕ} (ρ : PHPRestriction n) : Type :=
  { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons } ×
  { j : Fin n // j ∈ ρ.unassignedHoles }

instance restrictedVar_finite {n : ℕ} (ρ : PHPRestriction n) : Finite ρ.RestrictedVar :=
  Finite.of_injective (fun x : ρ.RestrictedVar => (x.1.1, x.2.1)) (by
    intro a b h
    cases a; cases b
    cases Prod.mk.inj h
    congr <;> exact Subtype.ext (by assumption))

/-- Variable substitution $x_{ij}^\rho$ into $\mathbb{F}_p[D^\rho \times R^\rho]$
(Krajíček `arXiv:2609.35927v2`, Section 4):
- $1$ if $i \in \mathrm{dom}(\rho)$ and $\rho(i) = j$,
- $0$ if $i \in \mathrm{dom}(\rho)$ and $\rho(i) \ne j$, or $j \in \mathrm{rng}(\rho)$ and $\rho^{-1}(j) \ne i$,
- $x_{ij}$ if $(i, j) \in D^\rho \times R^\rho$. -/
noncomputable def substVar {n : ℕ} (ρ : PHPRestriction n) (p : ℕ) (v : PHPVar n) :
    MvPolynomial ρ.RestrictedVar (ZMod p) :=
  if ρ.assign v.1 = some v.2 then
    1
  else if hi : v.1 ∈ ρ.unassignedPigeons then
    if hj : v.2 ∈ ρ.unassignedHoles then
      MvPolynomial.X (⟨v.1, hi⟩, ⟨v.2, hj⟩)
    else
      0
  else
    0

/-- Polynomial restriction homomorphism $g \mapsto g^\rho : \mathbb{F}_p[\mathrm{Var}(\neg\mathcal{PHP}_n)]
\to \mathbb{F}_p[D^\rho \times R^\rho]$. -/
noncomputable def restrictPoly {n : ℕ} (ρ : PHPRestriction n) (p : ℕ) :
    MvPolynomial (PHPVar n) (ZMod p) →ₐ[ZMod p] MvPolynomial ρ.RestrictedVar (ZMod p) :=
  MvPolynomial.aeval (ρ.substVar p)

private lemma totalDegree_X_le_one {V : Type} {p : ℕ} (x : V) :
    (MvPolynomial.X (R := ZMod p) x).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le (fun s hs => ?_)
  by_cases h : Finsupp.single x 1 = s
  · subst h; simp
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hs
    simp [h] at hs

lemma totalDegree_substVar_le_one {n : ℕ} (ρ : PHPRestriction n) (p : ℕ) (v : PHPVar n) :
    (ρ.substVar p v).totalDegree ≤ 1 := by
  unfold substVar
  split_ifs
  · simp
  · exact totalDegree_X_le_one _
  · simp
  · simp

lemma totalDegree_restrictPoly_le {n : ℕ} (ρ : PHPRestriction n) (p : ℕ)
    (g : MvPolynomial (PHPVar n) (ZMod p)) :
    (ρ.restrictPoly p g).totalDegree ≤ g.totalDegree := by
  rw [restrictPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum g.support _).trans ?_
  refine Finset.sup_le (fun m hm => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hsum :
      (∑ x : PHPVar n, ((ρ.substVar p x) ^ (m x)).totalDegree) ≤
        ∑ x : PHPVar n, m x := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simpa using Nat.mul_le_mul_left (m x) (ρ.totalDegree_substVar_le_one p x)
  have hsupp : (∑ x : PHPVar n, m x) = m.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hsum.trans (by rw [hsupp]; exact MvPolynomial.le_totalDegree hm)

/-- Restriction $g \mapsto g^\rho$ as an $\mathbb{F}_p$-linear map $S(n, d) \to S(n, d)^\rho$. -/
noncomputable def restrictLowDeg {n : ℕ} (ρ : PHPRestriction n) (p d : ℕ)
    (g : LowDegPoly (PHPVar n) p d) : LowDegPoly ρ.RestrictedVar p d :=
  ⟨ρ.restrictPoly p g.1, (ρ.totalDegree_restrictPoly_le p g.1).trans g.2⟩

/-- The restricted polynomial system $(\neg\mathcal{PHP}_n)^\rho$ on $D^\rho \times R^\rho$. -/
def restrictedSystem {n : ℕ} (ρ : PHPRestriction n) (p : ℕ) :
    Set (MvPolynomial ρ.RestrictedVar (ZMod p)) :=
  negPHPSystemOn { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons }
    { j : Fin n // j ∈ ρ.unassignedHoles } p

/-- Lifting $\omega = (\rho, L)$ to $S(n, d)$ by $\omega(g) := L(g^\rho)$
(Krajíček, *Proc. AMS* 2024, Definition 4.2(2) & `arXiv:2609.35927v2`, Definition 4.3(2)). -/
noncomputable def liftDesign {n : ℕ} (ρ : PHPRestriction n) {p d : ℕ}
    (L : LowDegPoly ρ.RestrictedVar p d → ZMod p) :
    LowDegPoly (PHPVar n) p d → ZMod p :=
  fun g => L (ρ.restrictLowDeg p d g)

end PHPRestriction

/-- Partial injective restrictions $\rho$ leaving $n_\rho = m$ unassigned holes. -/
noncomputable def ResWithHoles (n m : ℕ) : Finset (PHPRestriction n) :=
  Finset.univ.filter (fun ρ => ρ.nRho = m)

/-- Krajíček's restriction set $\mathsf{Res}(n, d)$ with $n_\rho = 2d$. -/
noncomputable abbrev ResSet (n d : ℕ) : Finset (PHPRestriction n) :=
  ResWithHoles n (2 * d)

/-- The finite set $\mathsf{Des}(n, d)^\rho$ of all degree-$d$ designs on $(\neg\mathcal{PHP}_n)^\rho$. -/
noncomputable def DesRhoSet {n : ℕ} (p d : ℕ) [NeZero p] (ρ : PHPRestriction n) :
    Finset (LowDegPoly ρ.RestrictedVar p d → ZMod p) :=
  letI : Finite ρ.RestrictedVar := PHPRestriction.restrictedVar_finite ρ
  letI : Fintype (LowDegPoly ρ.RestrictedVar p d → ZMod p) := Fintype.ofFinite _
  Finset.univ.filter (fun L => IsDesign (ρ.restrictedSystem p) d L)

/-- The pair sample space $\{ (\rho, L) \mid \rho \in \mathsf{Res}(n, d),\; L \in \mathsf{Des}(n, d)^\rho \}$
used in Krajíček `arXiv:2609.35927v2`, Lemma 5.1, Lemma 5.2, and Theorem 6.1. -/
noncomputable def OmegaPairSet (n p d : ℕ) [NeZero p] :
    Finset (Σ ρ : PHPRestriction n, (LowDegPoly ρ.RestrictedVar p d → ZMod p)) :=
  (ResSet n d).sigma (fun ρ => DesRhoSet p d ρ)

/-- The distinct-map candidate pseudo-solution set $\Omega(n, d) \subseteq \mathsf{Des}(n, d)$
(Krajíček, *Proc. AMS* 2024, Definition 4.2 with $n_\rho = 2d$, and `arXiv:2609.35927v2`,
Definition 4.3). -/
noncomputable def OmegaSet (n p d : ℕ) [NeZero p] :
    Finset (LowDegPoly (PHPVar n) p d → ZMod p) :=
  (OmegaPairSet n p d).image (fun s => s.1.liftDesign s.2)

/-- Restriction of $\Omega(n, d)$ from degree $d = n_\rho / 2$ to query degree $d_0 \le d$
(matching `Problem 3.5` / `Problem 4.4` when $d_0 \le n^\epsilon / 2$). -/
noncomputable def OmegaRestrictedSet (n p d₀ d : ℕ) [NeZero p] (hd : d₀ ≤ d) :
    Finset (LowDegPoly (PHPVar n) p d₀ → ZMod p) :=
  (OmegaSet n p d).image (restrictDesignDegree hd)

/-- Path-restriction subspace $W(P)^\rho = \mathsf{Span}(V(n, d)^\rho \cup A(P)^\rho)$
inside $S(n, d)^\rho$ (Krajíček `arXiv:2609.35927v2`, Section 5). -/
noncomputable def pathRestrictedSpan {n p d e' : ℕ}
    (T' : SearchTree (PHPVar n) p d (PHPVar n))
    (P : Fin e' → ZMod p) (ρ : PHPRestriction n) :
    Submodule (ZMod p) (LowDegPoly ρ.RestrictedVar p d) :=
  Submodule.span (ZMod p)
    ((phpIdealSubspace
        { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons }
        { j : Fin n // j ∈ ρ.unassignedHoles } p d :
        Set (LowDegPoly ρ.RestrictedVar p d)) ∪
      (ρ.restrictLowDeg p d) '' (T'.pathEquations (List.ofFn P)))

/-- Krajíček's indicator predicate $\chi(P, \rho)$ (`arXiv:2609.35927v2`, Section 5, Eq. (2)):
$\mathrm{lab}(P) \notin D^\rho \times R^\rho$ and $1 \notin \mathsf{Span}(W(P)^\rho)$. -/
def KrajicekChi {n p d e' : ℕ}
    (T' : SearchTree (PHPVar n) p d (PHPVar n))
    (P : Fin e' → ZMod p) (ρ : PHPRestriction n) : Prop :=
  let lbl := T'.pathLabel (List.ofFn P)
  ¬ (lbl.1 ∈ ρ.unassignedPigeons ∧ lbl.2 ∈ ρ.unassignedHoles) ∧
  (constLowDeg (V := ρ.RestrictedVar) (p := p) (d := d) 1) ∉ pathRestrictedSpan T' P ρ

/-- Uniform probability $\mathrm{Prob}_{\rho, P}[\chi(P, \rho) = 1]$ over $\rho \in \mathsf{Res}(n, d)$
and paths $P : \mathrm{Fin}\,e' \to \mathbb{F}_p$ (`arXiv:2609.35927v2`, Lemma 5.2 & Theorem 6.1 Eq. (3)). -/
noncomputable def krajicekChiProb {n p d e' : ℕ} [NeZero p]
    (T' : SearchTree (PHPVar n) p d (PHPVar n)) : ℚ :=
  let pairs := (ResSet n d).product (Finset.univ : Finset (Fin e' → ZMod p))
  ((pairs.filter (fun rp => KrajicekChi T' rp.2 rp.1)).card : ℚ) / (pairs.card : ℚ)

/-- Uniform pair-distribution error
$\mathrm{Prob}_{(\rho, L) \in \Omega(n, d)}[T'(\omega) \notin D^\rho \times R^\rho]$
(`arXiv:2609.35927v2`, Section 5 & Lemma 5.1). -/
noncomputable def pairTreeErrorProb {n p d : ℕ} [NeZero p]
    (T' : SearchTree (PHPVar n) p d (PHPVar n)) : ℚ :=
  let pairs := OmegaPairSet n p d
  ((pairs.filter (fun s =>
    let lbl := T'.eval (s.1.liftDesign s.2)
    ¬ (lbl.1 ∈ s.1.unassignedPigeons ∧ lbl.2 ∈ s.1.unassignedHoles))).card : ℚ) /
    (pairs.card : ℚ)

end TruthMines.PHPPseudoSolutions
