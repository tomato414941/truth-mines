module

public import TruthMines.BoundedDepthSymmetricIPS.Defs
public import TruthMines.BoundedDepthSymmetricIPS.Support
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Bounded-Depth Cycle Indistinguishability and `sym-IPS_LIN'` Size Lower Bound

Proves `bijTrace_bounded_depth_sym_ips_lin1_lower_bound`: any `(Sym_n × Sym_n)`-symmetric
`IPS_LIN'` refutation of `bijTraceAxiom r` (`n = 2^{r + 1}`) over `ℚ` of depth `≤ Δ`
(with no multilinearity or semantic degree restriction) has gate size at least
`min (k₀!) (m^p)` whenever `1 ≤ p`, `1 ≤ k₀`, `1 ≤ m`, `4 k₀ ≤ n`, `4 k₀ (p m + 2) ≤ n`,
and `16 p · 3^{2 p Δ + 1} ≤ n`.

The proof evaluates every gate of `C` without degree or multilinearity truncation on two
permutation-matrix pair assignments `(I_n, P_{C_n})` and `(I_n, P_{C_{n/2} ⊔ C_{n/2}})`
(with `.trace ↦ 1` and all auxiliary axiom placeholders `↦ 0`), extracting canonical
supports `(suppL g, suppR g)` of size `< p` via `Support.lean` and inducting on
`gateDepth C g` via signed-displacement local cycle isomorphisms (`LocalIsoOnSet`) and
uniform-fiber `3`-cycle-transitive orbit matching.
-/

@[expose] public section

namespace TruthMines.BoundedDepthSymmetricIPS

open TruthMines.CFILinearSymmetricIPS

/-! ## 1. Permutation-pair point assignments and axiom evaluations -/

/-- Variable assignment `BipVar n → ℚ` encoding the pair of `n × n` permutation matrices
`(P_σ, P_τ)` where `U_{i, j} = δ_{σ(i), j}` and `V_{j, i} = δ_{τ(j), i}`. -/
def xAssign {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : BipVar n → ℚ
  | (false, i, j) => if σ i = j then 1 else 0
  | (true, j, i) => if τ j = i then 1 else 0

/-- Full circuit variable assignment `(BipVar n ⊕ BijTraceAxiomIdx n) → ℚ` extending
`xAssign σ τ` by setting `.trace ↦ 1` and every non-trace placeholder `y ≠ .trace` to `0`. -/
def permPairAssign {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    BipVar n ⊕ BijTraceAxiomIdx n → ℚ
  | Sum.inl x => xAssign σ τ x
  | Sum.inr .trace => 1
  | Sum.inr (.uRow _) => 0
  | Sum.inr (.vRow _) => 0
  | Sum.inr (.uCol _) => 0
  | Sum.inr (.vCol _) => 0
  | Sum.inr (.uRowOrth _ _) => 0
  | Sum.inr (.vRowOrth _ _) => 0
  | Sum.inr (.uColOrth _ _) => 0
  | Sum.inr (.vColOrth _ _) => 0
  | Sum.inr (.uBool _ _) => 0
  | Sum.inr (.vBool _ _) => 0

/-- Combined input variable action of `π ∈ Sym_n × Sym_n` on `BipVar n ⊕ BijTraceAxiomIdx n`. -/
def bipSymMap {n : ℕ} (π : BipSymGroup n) :
    BipVar n ⊕ BijTraceAxiomIdx n → BipVar n ⊕ BijTraceAxiomIdx n :=
  Sum.map (bipActVar π) (bijTraceActAxiom π)

lemma bipSymMap_one (n : ℕ) :
    bipSymMap (1 : BipSymGroup n) = id := by
  funext z
  rcases z with ⟨b, a, c⟩ | y
  · cases b <;> rfl
  · cases y <;> rfl

lemma bipSymMap_mul {n : ℕ} (π₁ π₂ : BipSymGroup n) :
    bipSymMap (π₁ * π₂) = bipSymMap π₁ ∘ bipSymMap π₂ := by
  funext z
  rcases z with ⟨b, a, c⟩ | y
  · cases b <;> rfl
  · cases y <;> rfl

lemma permPairAssign_comp_bipSymMap {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (π : BipSymGroup n) :
    permPairAssign σ τ ∘ bipSymMap π =
      permPairAssign (π.2⁻¹ * σ * π.1) (π.1⁻¹ * τ * π.2) := by
  funext z
  rcases z with ⟨b, a, c⟩ | y
  · cases b
    · have hiff : σ (π.1 a) = π.2 c ↔ (π.2⁻¹ * σ * π.1) a = c := by
        simp only [Equiv.Perm.mul_apply]
        constructor
        · intro h; rw [h]; change (π.2⁻¹ * π.2) c = c; simp
        · intro h; rw [← h]; change σ (π.1 a) = (π.2 * π.2⁻¹) (σ (π.1 a)); simp
      simp only [Function.comp_apply, bipSymMap, Sum.map_inl, bipActVar,
        permPairAssign, xAssign, hiff]
    · have hiff : τ (π.2 a) = π.1 c ↔ (π.1⁻¹ * τ * π.2) a = c := by
        simp only [Equiv.Perm.mul_apply]
        constructor
        · intro h; rw [h]; change (π.1⁻¹ * π.1) c = c; simp
        · intro h; rw [← h]; change τ (π.2 a) = (π.1 * π.1⁻¹) (τ (π.2 a)); simp
      simp only [Function.comp_apply, bipSymMap, Sum.map_inl, bipActVar,
        permPairAssign, xAssign, hiff]
  · cases y <;> rfl

/-- Under `xAssign σ τ`, `uvPowSq n t` evaluates to the `(2^t)`-th power of `τ * σ`. -/
lemma aeval_uvPowSq {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ∀ (t : ℕ) (i i' : Fin n),
      MvPolynomial.aeval (xAssign σ τ) (uvPowSq n t i i') =
        if ((τ * σ) ^ (2 ^ t)) i = i' then 1 else 0
  | 0, i, i' => by
      simp only [uvPowSq, Matrix.mul_apply, uVarMat, vVarMat, map_sum, map_mul,
        MvPolynomial.aeval_X, xAssign, pow_zero, pow_one, Equiv.Perm.mul_apply]
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro j _ hj
        have hne : σ i ≠ j := Ne.symm hj
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ (σ i)) hnot
  | t + 1, i, i' => by
      simp only [uvPowSq, Matrix.mul_apply, map_sum, map_mul]
      simp_rw [aeval_uvPowSq σ τ t]
      let ρ := (τ * σ) ^ (2 ^ t)
      have hpow : (τ * σ) ^ (2 ^ (t + 1)) = ρ * ρ := by
        rw [pow_succ, mul_two, pow_add]
      rw [hpow]
      rw [Finset.sum_eq_single (ρ i)]
      · change (if ρ i = ρ i then (1 : ℚ) else 0) * (if ρ (ρ i) = i' then 1 else 0) =
          if (ρ * ρ) i = i' then 1 else 0
        simp only [↓reduceIte, one_mul]
        rfl
      · intro j _ hj
        have hne : ρ i ≠ j := Ne.symm hj
        simp [ρ, hne]
      · intro hnot
        exact absurd (Finset.mem_univ (ρ i)) hnot

/-- Every non-trace axiom in `bijTraceAxiom r` vanishes identically under `xAssign σ τ`. -/
lemma aeval_bijTraceAxiom_of_ne_trace {r : ℕ}
    (σ τ : Equiv.Perm (Fin (dimN r)))
    {y : BijTraceAxiomIdx (dimN r)} (hy : y ≠ .trace) :
    MvPolynomial.aeval (xAssign σ τ) (bijTraceAxiom r y) = 0 := by
  cases y with
  | trace => exact absurd rfl hy
  | uRow i =>
      simp only [bijTraceAxiom, map_sub, map_sum, map_one, MvPolynomial.aeval_X, xAssign]
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  | vRow j =>
      simp only [bijTraceAxiom, map_sub, map_sum, map_one, MvPolynomial.aeval_X, xAssign]
      rw [Finset.sum_eq_single (τ j)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  | uCol j =>
      simp only [bijTraceAxiom, map_sub, map_sum, map_one, MvPolynomial.aeval_X, xAssign]
      rw [Finset.sum_eq_single (σ⁻¹ j)]
      · simp
      · intro i _ hi
        have hne : σ i ≠ j := fun h => hi (by rw [← h]; change i = (σ⁻¹ * σ) i; simp)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  | vCol i =>
      simp only [bijTraceAxiom, map_sub, map_sum, map_one, MvPolynomial.aeval_X, xAssign]
      rw [Finset.sum_eq_single (τ⁻¹ i)]
      · simp
      · intro j _ hj
        have hne : τ j ≠ i := fun h => hj (by rw [← h]; change j = (τ⁻¹ * τ) j; simp)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  | uRowOrth i p =>
      simp only [bijTraceAxiom, map_mul, MvPolynomial.aeval_X, xAssign]
      by_cases h1 : σ i = p.1.1
      · simp [h1]; exact p.2
      · simp [h1]
  | vRowOrth j p =>
      simp only [bijTraceAxiom, map_mul, MvPolynomial.aeval_X, xAssign]
      by_cases h1 : τ j = p.1.1
      · simp [h1]; exact p.2
      · simp [h1]
  | uColOrth j p =>
      simp only [bijTraceAxiom, map_mul, MvPolynomial.aeval_X, xAssign]
      by_cases h1 : σ p.1.1 = j
      · have h2 : σ p.1.2 ≠ j := fun h => p.2 (σ.injective (h1.trans h.symm))
        simp [h1, h2]
      · simp [h1]
  | vColOrth i p =>
      simp only [bijTraceAxiom, map_mul, MvPolynomial.aeval_X, xAssign]
      by_cases h1 : τ p.1.1 = i
      · have h2 : τ p.1.2 ≠ i := fun h => p.2 (τ.injective (h1.trans h.symm))
        simp [h1, h2]
      · simp [h1]
  | uBool i j =>
      simp only [bijTraceAxiom, map_sub, map_pow, MvPolynomial.aeval_X, xAssign]
      by_cases h : σ i = j <;> simp [h]
  | vBool j i =>
      simp only [bijTraceAxiom, map_sub, map_pow, MvPolynomial.aeval_X, xAssign]
      by_cases h : τ j = i <;> simp [h]

/-- Primary-placeholder evaluation identity for any `IPS_LIN'` certificate of `bijTraceAxiom r`:
at any permutation-matrix pair `(σ, τ)`, `(aeval (xAssign σ τ) (bijTraceAxiom r .trace)) *
(aeval (permPairAssign σ τ) P) = 1`. -/
lemma trace_mul_aeval_permPairAssign_eq_one {r : ℕ}
    {P : MvPolynomial (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ}
    (hcert : IsIPSCertificate (bijTraceAxiom r) P)
    (hlin : IsProjectedPrimaryLinear .trace P)
    (σ τ : Equiv.Perm (Fin (dimN r))) :
    MvPolynomial.aeval (xAssign σ τ) (bijTraceAxiom r .trace) *
      MvPolynomial.aeval (permPairAssign σ τ) P = 1 := by
  rcases hlin with ⟨g, hg⟩
  let tVal : ℚ := MvPolynomial.aeval (xAssign σ τ) (bijTraceAxiom r .trace)
  let φ : ℚ → (BipVar (dimN r) ⊕ Unit → ℚ) :=
    fun c => Sum.elim (xAssign σ τ) (fun _ => c)
  have hcomp_one :
      (MvPolynomial.aeval (φ 1)).comp
        (restrictToPrimaryPlaceholder (X := BipVar (dimN r)) (F := ℚ) .trace) =
      MvPolynomial.aeval (permPairAssign σ τ) := by
    ext z
    rcases z with x | y
    · simp [restrictToPrimaryPlaceholder, φ, permPairAssign]
    · cases y <;> simp [restrictToPrimaryPlaceholder, φ, permPairAssign]
  have hP_one :
      MvPolynomial.aeval (permPairAssign σ τ) P =
        MvPolynomial.aeval (xAssign σ τ) g := by
    rw [← hcomp_one, AlgHom.comp_apply, hg, map_mul, MvPolynomial.aeval_X]
    have hren :
        MvPolynomial.aeval (φ 1) (MvPolynomial.rename Sum.inl g) =
          MvPolynomial.aeval (xAssign σ τ) g := by
      rw [MvPolynomial.aeval_rename]
      rfl
    rw [hren]
    simp [φ]
  have hcomp_ax :
      (MvPolynomial.aeval (φ tVal)).comp
        (restrictToPrimaryPlaceholder (X := BipVar (dimN r)) (F := ℚ) .trace) =
      (MvPolynomial.aeval (xAssign σ τ)).comp (evalAxioms (bijTraceAxiom r)) := by
    ext z
    rcases z with x | y
    · simp [restrictToPrimaryPlaceholder, evalAxioms, φ]
    · by_cases hy : y = .trace
      · subst y
        simp [restrictToPrimaryPlaceholder, evalAxioms, φ, tVal]
      · simp only [AlgHom.comp_apply, restrictToPrimaryPlaceholder, evalAxioms,
          MvPolynomial.aeval_X, Sum.elim_inr, hy, ↓reduceIte, map_zero]
        exact (aeval_bijTraceAxiom_of_ne_trace σ τ hy).symm
  have hP_ax :
      MvPolynomial.aeval (xAssign σ τ) (evalAxioms (bijTraceAxiom r) P) =
        tVal * MvPolynomial.aeval (xAssign σ τ) g := by
    change ((MvPolynomial.aeval (xAssign σ τ)).comp (evalAxioms (bijTraceAxiom r))) P = _
    rw [← hcomp_ax, AlgHom.comp_apply, hg, map_mul, MvPolynomial.aeval_X]
    have hren :
        MvPolynomial.aeval (φ tVal) (MvPolynomial.rename Sum.inl g) =
          MvPolynomial.aeval (xAssign σ τ) g := by
      rw [MvPolynomial.aeval_rename]
      rfl
    rw [hren]
    simp [φ]
  rw [hcert.2, map_one] at hP_ax
  rw [hP_one]
  exact hP_ax.symm

/-! ## 2. Single-cycle (`C_{2k}`) and double-cycle (`C_k ⊔ C_k`) permutations -/

/-- Cyclic shift `i ↦ (i + 1) mod m` on `Fin m` for `0 < m`. -/
def cyclicShift {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i.1 + 1 + (m - 1) = i.1 + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i.1 + (m - 1) + 1 = i.1 + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

lemma cyclicShift_pow_apply {m : ℕ} (hm : 0 < m) :
    ∀ (t : ℕ) (i : Fin m),
      ((cyclicShift hm ^ t) i).1 = (i.1 + t) % m
  | 0, i => by
      change i.1 = (i.1 + 0) % m
      rw [Nat.add_zero, Nat.mod_eq_of_lt i.2]
  | t + 1, i => by
      have hstep : ∀ x : Fin m, (cyclicShift hm x).1 = (x.1 + 1) % m := fun _ => rfl
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, cyclicShift_pow_apply hm t i,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma cyclicShift_pow_self {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (cyclicShift hm ^ m) i = i := by
  ext
  rw [cyclicShift_pow_apply hm m i, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

lemma cyclicShift_pow_ne {m : ℕ} (hm : 0 < m) {t : ℕ} (ht0 : 0 < t) (htm : t < m)
    (i : Fin m) :
    (cyclicShift hm ^ t) i ≠ i := by
  intro hEq
  have hval : (i.1 + t) % m = i.1 := by
    rw [← cyclicShift_pow_apply hm t i, hEq]
  by_cases hlt : i.1 + t < m
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hge : m ≤ i.1 + t := Nat.le_of_not_lt hlt
    have hsub_lt : i.1 + t - m < m := by have := i.2; omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hval
    omega

/-- Decomposition `Fin (2^{r + 1}) ≃ Fin (2^r) ⊕ Fin (2^r)`. -/
def finDimSplit (r : ℕ) : Fin (dimN r) ≃ Fin (2 ^ r) ⊕ Fin (2 ^ r) where
  toFun i :=
    if h : i.1 < 2 ^ r then
      Sum.inl ⟨i.1, h⟩
    else
      Sum.inr ⟨i.1 - 2 ^ r, by
        have hi : (i : ℕ) < dimN r := i.2
        have hdim : dimN r = 2 ^ r * 2 := pow_succ 2 r
        omega⟩
  invFun
    | Sum.inl a => ⟨a.1, by
        have ha : (a : ℕ) < 2 ^ r := a.2
        have hdim : dimN r = 2 ^ r * 2 := pow_succ 2 r
        omega⟩
    | Sum.inr b => ⟨2 ^ r + b.1, by
        have hb : (b : ℕ) < 2 ^ r := b.2
        have hdim : dimN r = 2 ^ r * 2 := pow_succ 2 r
        omega⟩
  left_inv i := by
    by_cases h : i.1 < 2 ^ r
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega
  right_inv x := by
    rcases x with a | b
    · dsimp only
      simp [a.2]
    · dsimp only
      have hnot : ¬ (2 ^ r + b.1 < 2 ^ r) := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
      ext
      dsimp only
      omega

/-- Single `2^{r + 1}`-cycle on `Fin (dimN r)`. -/
def singleCyclePerm (r : ℕ) : Equiv.Perm (Fin (dimN r)) :=
  cyclicShift (Nat.pow_pos (by decide : 0 < 2))

/-- Disjoint union of two `2^r`-cycles on `Fin (dimN r)`. -/
def twoCyclePerm (r : ℕ) : Equiv.Perm (Fin (dimN r)) :=
  Equiv.permCongr (finDimSplit r).symm
    (Equiv.Perm.sumCongr
      (cyclicShift (Nat.pow_pos (by decide : 0 < 2)))
      (cyclicShift (Nat.pow_pos (by decide : 0 < 2))))

lemma twoCyclePerm_pow (r t : ℕ) :
    (twoCyclePerm r) ^ t =
      Equiv.permCongr (finDimSplit r).symm
        (Equiv.Perm.sumCongr
          ((cyclicShift (Nat.pow_pos (by decide : 0 < 2))) ^ t)
          ((cyclicShift (Nat.pow_pos (by decide : 0 < 2))) ^ t)) := by
  induction t with
  | zero =>
      refine Equiv.ext fun i => ?_
      simp
  | succ t ih =>
      rw [pow_succ, ih, pow_succ]
      refine Equiv.ext fun i => ?_
      dsimp only [twoCyclePerm]
      simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
      rcases h : finDimSplit r i with a | b <;>
        simp

lemma aeval_trace_singleCyclePerm (r : ℕ) :
    MvPolynomial.aeval (xAssign (1 : Equiv.Perm (Fin (dimN r))) (singleCyclePerm r))
      (bijTraceAxiom r .trace) = 1 := by
  simp only [bijTraceAxiom, map_add, map_sum, map_one]
  have hterm : ∀ i : Fin (dimN r),
      MvPolynomial.aeval (xAssign 1 (singleCyclePerm r)) (uvPowSq (dimN r) r i i) = 0 := by
    intro i
    rw [aeval_uvPowSq, mul_one]
    have hlt : 2 ^ r < dimN r := by
      dsimp only [dimN]
      rw [pow_succ]
      have : 0 < 2 ^ r := Nat.pow_pos (by decide)
      omega
    have hne : ((singleCyclePerm r) ^ (2 ^ r)) i ≠ i :=
      cyclicShift_pow_ne (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) hlt i
    simp [hne]
  simp [hterm]

lemma aeval_trace_twoCyclePerm (r : ℕ) :
    MvPolynomial.aeval (xAssign (1 : Equiv.Perm (Fin (dimN r))) (twoCyclePerm r))
      (bijTraceAxiom r .trace) = (dimN r : ℚ) + 1 := by
  simp only [bijTraceAxiom, map_add, map_sum, map_one]
  have hterm : ∀ i : Fin (dimN r),
      MvPolynomial.aeval (xAssign 1 (twoCyclePerm r)) (uvPowSq (dimN r) r i i) = 1 := by
    intro i
    rw [aeval_uvPowSq, mul_one, twoCyclePerm_pow]
    have hid :
        Equiv.Perm.sumCongr
          ((cyclicShift (m := 2 ^ r) (Nat.pow_pos (by decide))) ^ (2 ^ r))
          ((cyclicShift (m := 2 ^ r) (Nat.pow_pos (by decide))) ^ (2 ^ r)) = 1 := by
      refine Equiv.ext fun x => ?_
      rcases x with a | b
      · simp [cyclicShift_pow_self]
      · simp [cyclicShift_pow_self]
    rw [hid]
    simp
  simp [hterm]

/-! ## 3. Bipartite step permutations, girth `≥ n`, and signed-displacement `LocalIsoOnSet` -/

/-- Single color-flipping step permutation on `Bool × Fin n` associated to `(σ, τ)`:
`(false, i) ↦ (true, σ i)` and `(true, j) ↦ (false, τ j)`. -/
def stepPerm {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Equiv.Perm (Bool × Fin n) where
  toFun
    | (false, i) => (true, σ i)
    | (true, j) => (false, τ j)
  invFun
    | (true, j) => (false, σ⁻¹ j)
    | (false, i) => (true, τ⁻¹ i)
  left_inv
    | (false, i) => by
        dsimp only
        have : σ⁻¹ (σ i) = i := by change (σ⁻¹ * σ) i = i; simp
        rw [this]
    | (true, j) => by
        dsimp only
        have : τ⁻¹ (τ j) = j := by change (τ⁻¹ * τ) j = j; simp
        rw [this]
  right_inv
    | (false, i) => by
        dsimp only
        have : τ (τ⁻¹ i) = i := by change (τ * τ⁻¹) i = i; simp
        rw [this]
    | (true, j) => by
        dsimp only
        have : σ (σ⁻¹ j) = j := by change (σ * σ⁻¹) j = j; simp
        rw [this]

/-- Color-preserving vertex permutation on `Bool × Fin n` induced by `π ∈ Sym_n × Sym_n`. -/
def bipVertexPerm {n : ℕ} (π : BipSymGroup n) : Equiv.Perm (Bool × Fin n) where
  toFun
    | (false, i) => (false, π.1 i)
    | (true, j) => (true, π.2 j)
  invFun
    | (false, i) => (false, π.1⁻¹ i)
    | (true, j) => (true, π.2⁻¹ j)
  left_inv
    | (false, i) => by
        dsimp only
        have : π.1⁻¹ (π.1 i) = i := by change (π.1⁻¹ * π.1) i = i; simp
        rw [this]
    | (true, j) => by
        dsimp only
        have : π.2⁻¹ (π.2 j) = j := by change (π.2⁻¹ * π.2) j = j; simp
        rw [this]
  right_inv
    | (false, i) => by
        dsimp only
        have : π.1 (π.1⁻¹ i) = i := by change (π.1 * π.1⁻¹) i = i; simp
        rw [this]
    | (true, j) => by
        dsimp only
        have : π.2 (π.2⁻¹ j) = j := by change (π.2 * π.2⁻¹) j = j; simp
        rw [this]

lemma stepPerm_conj {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (π : BipSymGroup n) :
    stepPerm (π.2⁻¹ * σ * π.1) (π.1⁻¹ * τ * π.2) =
      (bipVertexPerm π)⁻¹ * stepPerm σ τ * bipVertexPerm π := by
  refine Equiv.ext fun v => ?_
  rcases v with ⟨b, a⟩
  cases b <;> rfl

lemma zpow_conj_apply {α : Type*} (η Φ : Equiv.Perm α) (z : ℤ) (v : α) :
    ((η⁻¹ * Φ * η) ^ z) v = η⁻¹ ((Φ ^ z) (η v)) := by
  have hconj : (η⁻¹ * Φ * η) ^ z = η⁻¹ * (Φ ^ z) * η := by
    simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj η⁻¹) Φ z).symm
  rw [hconj]
  rfl

/-- A bipartite step permutation on `Bool × Fin n` flips color at every step and has no cycles
of positive length `< n`. -/
structure GoodBipPerm (n : ℕ) (Φ : Equiv.Perm (Bool × Fin n)) : Prop where
  flip_color : ∀ v : Bool × Fin n, (Φ v).1 = !v.1
  no_short_cycle : ∀ (v : Bool × Fin n) (t : ℕ), 0 < t → t < n → (Φ ^ t) v ≠ v

lemma GoodBipPerm.inv_flip_color {n : ℕ} {Φ : Equiv.Perm (Bool × Fin n)}
    (hΦ : GoodBipPerm n Φ) (v : Bool × Fin n) :
    (Φ⁻¹ v).1 = !v.1 := by
  have h1 := hΦ.flip_color (Φ⁻¹ v)
  have h2 : Φ (Φ⁻¹ v) = v := by change (Φ * Φ⁻¹) v = v; simp
  rw [h2] at h1
  cases h3 : (Φ⁻¹ v).1 <;> cases h4 : v.1 <;> simp_all

lemma GoodBipPerm.zpow_fst_eq {n : ℕ} {Φ₁ Φ₀ : Equiv.Perm (Bool × Fin n)}
    (h₁ : GoodBipPerm n Φ₁) (h₀ : GoodBipPerm n Φ₀)
    {v₁ v₀ : Bool × Fin n} (hv : v₁.1 = v₀.1) (z : ℤ) :
    ((Φ₁ ^ z) v₁).1 = ((Φ₀ ^ z) v₀).1 := by
  induction z with
  | zero => simpa using hv
  | succ k ih =>
      have hk1 : (k : ℤ) + 1 = 1 + (k : ℤ) := by omega
      rw [hk1, zpow_add, zpow_add, zpow_one, zpow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, h₁.flip_color, h₀.flip_color, ih]
  | pred k ih =>
      have hk1 : -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) := by omega
      rw [hk1, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, h₁.inv_flip_color, h₀.inv_flip_color, ih]

lemma GoodBipPerm.zpow_eq_self_iff {n : ℕ} {Φ : Equiv.Perm (Bool × Fin n)}
    (hΦ : GoodBipPerm n Φ) (v : Bool × Fin n) {z : ℤ} (hz : z.natAbs < n) :
    (Φ ^ z) v = v ↔ z = 0 := by
  constructor
  · intro heq
    rcases z with (_ | t) | t
    · rfl
    · exfalso
      have ht : t + 1 < n := hz
      exact hΦ.no_short_cycle v (t + 1) (Nat.succ_pos t) ht heq
    · exfalso
      have ht : t + 1 < n := hz
      have hpos : (Φ ^ (t + 1)) v = v := by
        have hmul := congrArg (fun u => (Φ ^ (t + 1)) u) heq
        change ((Φ ^ (t + 1 : ℤ)) * (Φ ^ (Int.negSucc t))) v = (Φ ^ (t + 1)) v at hmul
        have hsum : (t + 1 : ℤ) + Int.negSucc t = 0 := by omega
        rw [← zpow_add, hsum, zpow_zero] at hmul
        exact hmul.symm
      exact hΦ.no_short_cycle v (t + 1) (Nat.succ_pos t) ht hpos
  · rintro rfl
    rfl

lemma GoodBipPerm.conj_bipVertexPerm {n : ℕ} {Φ : Equiv.Perm (Bool × Fin n)}
    (hΦ : GoodBipPerm n Φ) (π : BipSymGroup n) :
    GoodBipPerm n ((bipVertexPerm π)⁻¹ * Φ * bipVertexPerm π) where
  flip_color v := by
    rcases v with ⟨b, a⟩
    have h1 := hΦ.flip_color (bipVertexPerm π (b, a))
    have hcol : ∀ u : Bool × Fin n, ((bipVertexPerm π)⁻¹ u).1 = u.1 := by
      rintro ⟨c, i⟩; cases c <;> rfl
    have hcol2 : (bipVertexPerm π (b, a)).1 = b := by cases b <;> rfl
    simp only [Equiv.Perm.mul_apply, hcol, h1, hcol2]
  no_short_cycle v t ht0 htn heq := by
    have hpow : (((bipVertexPerm π)⁻¹ * Φ * bipVertexPerm π) ^ t) v =
        (bipVertexPerm π)⁻¹ ((Φ ^ t) (bipVertexPerm π v)) := by
      have hc : ((bipVertexPerm π)⁻¹ * Φ * bipVertexPerm π) ^ t =
          (bipVertexPerm π)⁻¹ * (Φ ^ t) * bipVertexPerm π := by
        simpa [MulAut.conj_apply] using (map_pow (MulAut.conj (bipVertexPerm π)⁻¹) Φ t).symm
      rw [hc]
      rfl
    rw [hpow] at heq
    have heq' := congrArg (bipVertexPerm π) heq
    have hcancel : bipVertexPerm π ((bipVertexPerm π)⁻¹ ((Φ ^ t) (bipVertexPerm π v))) =
        (Φ ^ t) (bipVertexPerm π v) := by
      change (bipVertexPerm π * (bipVertexPerm π)⁻¹) _ = _
      simp
    rw [hcancel] at heq'
    exact hΦ.no_short_cycle (bipVertexPerm π v) t ht0 htn heq'

lemma stepPerm_pow_two_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ∀ s : ℕ,
      (∀ i : Fin n, ((stepPerm σ τ) ^ (2 * s)) (false, i) = (false, ((τ * σ) ^ s) i)) ∧
      (∀ j : Fin n, ((stepPerm σ τ) ^ (2 * s)) (true, j) = (true, ((σ * τ) ^ s) j))
  | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | s + 1 => by
      obtain ⟨hL, hR⟩ := stepPerm_pow_two_mul σ τ s
      have hexp : 2 * (s + 1) = 2 + 2 * s := by omega
      constructor
      · intro i
        rw [hexp, pow_add, Equiv.Perm.mul_apply, hL i, sq, pow_succ']
        rfl
      · intro j
        rw [hexp, pow_add, Equiv.Perm.mul_apply, hR j, sq, pow_succ']
        rfl

lemma goodBipPerm_singleCycle (r : ℕ) :
    GoodBipPerm (dimN r) (stepPerm 1 (singleCyclePerm r)) where
  flip_color v := by rcases v with ⟨b, _⟩; cases b <;> rfl
  no_short_cycle v t ht0 htn heq := by
    by_cases hodd : t % 2 = 1
    · have hk : t = 2 * (t / 2) + 1 := by omega
      rw [hk, pow_succ', Equiv.Perm.mul_apply] at heq
      obtain ⟨hL, hR⟩ := stepPerm_pow_two_mul 1 (singleCyclePerm r) (t / 2)
      rcases v with ⟨b, i⟩
      cases b
      · rw [hL i] at heq
        exact Bool.noConfusion (congrArg Prod.fst heq)
      · rw [hR i] at heq
        exact Bool.noConfusion (congrArg Prod.fst heq)
    · have hk : t = 2 * (t / 2) := by omega
      have hs0 : 0 < t / 2 := by omega
      have hsn : t / 2 < dimN r := by omega
      rw [hk] at heq
      obtain ⟨hL, hR⟩ := stepPerm_pow_two_mul 1 (singleCyclePerm r) (t / 2)
      rcases v with ⟨b, i⟩
      cases b
      · rw [hL i, mul_one] at heq
        exact cyclicShift_pow_ne (Nat.pow_pos (by decide)) hs0 hsn i (congrArg Prod.snd heq)
      · rw [hR i, one_mul] at heq
        exact cyclicShift_pow_ne (Nat.pow_pos (by decide)) hs0 hsn i (congrArg Prod.snd heq)

lemma goodBipPerm_twoCycle (r : ℕ) :
    GoodBipPerm (dimN r) (stepPerm 1 (twoCyclePerm r)) where
  flip_color v := by rcases v with ⟨b, _⟩; cases b <;> rfl
  no_short_cycle v t ht0 htn heq := by
    by_cases hodd : t % 2 = 1
    · have hk : t = 2 * (t / 2) + 1 := by omega
      rw [hk, pow_succ', Equiv.Perm.mul_apply] at heq
      obtain ⟨hL, hR⟩ := stepPerm_pow_two_mul 1 (twoCyclePerm r) (t / 2)
      rcases v with ⟨b, i⟩
      cases b
      · rw [hL i] at heq
        exact Bool.noConfusion (congrArg Prod.fst heq)
      · rw [hR i] at heq
        exact Bool.noConfusion (congrArg Prod.fst heq)
    · have hk : t = 2 * (t / 2) := by omega
      have hs0 : 0 < t / 2 := by omega
      have hsk : t / 2 < 2 ^ r := by
        dsimp only [dimN] at htn
        rw [pow_succ] at htn
        omega
      rw [hk] at heq
      obtain ⟨hL, hR⟩ := stepPerm_pow_two_mul 1 (twoCyclePerm r) (t / 2)
      have hne_two : ∀ i : Fin (dimN r), ((twoCyclePerm r) ^ (t / 2)) i ≠ i := by
        intro i hi
        rw [twoCyclePerm_pow] at hi
        have hi' := congrArg (finDimSplit r) hi
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hi'
        rcases hsp : finDimSplit r i with a | b
        · rw [hsp] at hi'
          simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hi'
          exact cyclicShift_pow_ne (Nat.pow_pos (by decide)) hs0 hsk a hi'
        · rw [hsp] at hi'
          simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hi'
          exact cyclicShift_pow_ne (Nat.pow_pos (by decide)) hs0 hsk b hi'
      rcases v with ⟨b, i⟩
      cases b
      · rw [hL i, mul_one] at heq
        exact hne_two i (congrArg Prod.snd heq)
      · rw [hR i, one_mul] at heq
        exact hne_two i (congrArg Prod.snd heq)

/-! ## 4. Signed-displacement `LocalIsoOnSet` and telescoping tuple extension -/

/-- Bipartite vertex subset `({false} × S_L) ∪ ({true} × S_R) ⊆ Bool × Fin n`. -/
def bipSet {n : ℕ} (SL SR : Finset (Fin n)) : Finset (Bool × Fin n) :=
  SL.image (fun i => (false, i)) ∪ SR.image (fun j => (true, j))

lemma mem_bipSet_false {n : ℕ} {SL SR : Finset (Fin n)} {i : Fin n} :
    (false, i) ∈ bipSet SL SR ↔ i ∈ SL := by
  simp [bipSet]

lemma mem_bipSet_true {n : ℕ} {SL SR : Finset (Fin n)} {j : Fin n} :
    (true, j) ∈ bipSet SL SR ↔ j ∈ SR := by
  simp [bipSet]

/-- `θ` is a local signed-displacement isomorphism up to bound `D` from `Φ₁` on `X` to `Φ₀` on
`X.image θ`. -/
def LocalIsoOnSet {n : ℕ} (Φ₁ Φ₀ : Equiv.Perm (Bool × Fin n)) (D : ℕ)
    (X : Finset (Bool × Fin n)) (θ : Bool × Fin n → Bool × Fin n) : Prop :=
  (∀ x ∈ X, (θ x).1 = x.1) ∧
  (∀ x ∈ X, ∀ y ∈ X, ∀ z : ℤ, z.natAbs ≤ D →
    ((Φ₁ ^ z) x = y ↔ (Φ₀ ^ z) (θ x) = θ y))

lemma LocalIsoOnSet.mono {n : ℕ} {Φ₁ Φ₀ : Equiv.Perm (Bool × Fin n)} {D₁ D₂ : ℕ}
    (hD : D₁ ≤ D₂) {X : Finset (Bool × Fin n)} {θ : Bool × Fin n → Bool × Fin n}
    (h : LocalIsoOnSet Φ₁ Φ₀ D₂ X θ) :
    LocalIsoOnSet Φ₁ Φ₀ D₁ X θ :=
  ⟨h.1, fun x hx y hy z hz => h.2 x hx y hy z (le_trans hz hD)⟩

lemma LocalIsoOnSet.injOn {n : ℕ} {Φ₁ Φ₀ : Equiv.Perm (Bool × Fin n)} {D : ℕ}
    {X : Finset (Bool × Fin n)} {θ : Bool × Fin n → Bool × Fin n}
    (h : LocalIsoOnSet Φ₁ Φ₀ D X θ) {x y : Bool × Fin n} (hx : x ∈ X) (hy : y ∈ X)
    (hθ : θ x = θ y) : x = y := by
  have h0 := h.2 x hx y hy 0 (by simp)
  simpa using h0.mpr hθ

private lemma natAbs_sub_le_two_mul {D : ℕ} {z₁ z₂ : ℤ}
    (h₁ : z₁.natAbs ≤ D) (h₂ : z₂.natAbs ≤ D) :
    (z₁ - z₂).natAbs ≤ 2 * D := by
  have htri : (z₁ - z₂).natAbs ≤ z₁.natAbs + z₂.natAbs := Int.natAbs_sub_le z₁ z₂
  omega

/-- **One-vertex extension lemma for `LocalIsoOnSet`:**
Given a local displacement isomorphism `θ` on `X` at bound `2 * D` (with `D < n`), for any fixed
color `b : Bool`, there is a bijection `β` from available vertices `{w | (b, w) ∉ X}` to
`{w' | (b, w') ∉ X.image θ}` such that extending `θ` by `(b, w) ↦ (b, β w)` preserves
`LocalIsoOnSet` at bound `D` on `insert (b, w) X`. -/
lemma extend_localIso_one_vertex {n : ℕ}
    {Φ₁ Φ₀ : Equiv.Perm (Bool × Fin n)}
    (hΦ₁ : GoodBipPerm n Φ₁) (hΦ₀ : GoodBipPerm n Φ₀)
    {D : ℕ} (hDn : D < n)
    {X : Finset (Bool × Fin n)} {θ : Bool × Fin n → Bool × Fin n}
    (hIso : LocalIsoOnSet Φ₁ Φ₀ (2 * D) X θ)
    (b : Bool) :
    let Rem₁ := Finset.univ.filter (fun w : Fin n => (b, w) ∉ X)
    let Rem₀ := Finset.univ.filter (fun w' : Fin n => (b, w') ∉ X.image θ)
    ∃ β : {w : Fin n // w ∈ Rem₁} ≃ {w' : Fin n // w' ∈ Rem₀},
      ∀ w : {w : Fin n // w ∈ Rem₁},
        LocalIsoOnSet Φ₁ Φ₀ D (insert (b, w.1) X)
          (fun u => if u = (b, w.1) then (b, (β w).1) else θ u) := by
  classical
  intro Rem₁ Rem₀
  let Zset : Finset ℤ := Finset.Icc (-(D : ℤ)) (D : ℤ)
  have hZset : ∀ z : ℤ, z ∈ Zset ↔ z.natAbs ≤ D := by
    intro z
    simp only [Zset, Finset.mem_Icc]
    omega
  let Near₁ : Finset (Fin n) :=
    Rem₁.filter (fun w => ∃ x ∈ X, ∃ z ∈ Zset, (Φ₁ ^ z) x = (b, w))
  let Near₀ : Finset (Fin n) :=
    Rem₀.filter (fun w' => ∃ x ∈ X, ∃ z ∈ Zset, (Φ₀ ^ z) (θ x) = (b, w'))
  -- Canonical near-zone correspondence `(Φ₁ ^ z) x = (b, w) ↔ (Φ₀ ^ z) (θ x) = (b, w')`.
  have hNear₁_map : ∀ w ∈ Near₁,
      ∃! w' : Fin n, w' ∈ Near₀ ∧
        ∀ x ∈ X, ∀ z : ℤ, z.natAbs ≤ D →
          ((Φ₁ ^ z) x = (b, w) ↔ (Φ₀ ^ z) (θ x) = (b, w')) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwRem, x₀, hx₀, z₀, hz₀Z, hxz₀⟩
    have hz₀ : z₀.natAbs ≤ D := (hZset z₀).mp hz₀Z
    let v' : Bool × Fin n := (Φ₀ ^ z₀) (θ x₀)
    have hv'_fst : v'.1 = b := by
      have hcol := hΦ₁.zpow_fst_eq hΦ₀ (hIso.1 x₀ hx₀).symm z₀
      rw [hxz₀] at hcol
      exact hcol.symm
    let w' : Fin n := v'.2
    have hv'_eq : (Φ₀ ^ z₀) (θ x₀) = (b, w') := Prod.ext hv'_fst rfl
    have hiff_all : ∀ x ∈ X, ∀ z : ℤ, z.natAbs ≤ D →
        ((Φ₁ ^ z) x = (b, w) ↔ (Φ₀ ^ z) (θ x) = (b, w')) := by
      intro x hx z hz
      rw [← hxz₀, ← hv'_eq]
      have hsub : (z - z₀).natAbs ≤ 2 * D := natAbs_sub_le_two_mul hz hz₀
      have h1 : (Φ₁ ^ z) x = (Φ₁ ^ z₀) x₀ ↔ (Φ₁ ^ (z - z₀)) x = x₀ := by
        constructor
        · intro heq
          have hm := congrArg (fun u => (Φ₁ ^ (-z₀)) u) heq
          change ((Φ₁ ^ (-z₀)) * (Φ₁ ^ z)) x = ((Φ₁ ^ (-z₀)) * (Φ₁ ^ z₀)) x₀ at hm
          rw [← zpow_add, ← zpow_add] at hm
          have hs1 : -z₀ + z = z - z₀ := by omega
          have hs2 : -z₀ + z₀ = 0 := by omega
          rw [hs1, hs2, zpow_zero] at hm
          exact hm
        · intro heq
          have hm := congrArg (fun u => (Φ₁ ^ z₀) u) heq
          change ((Φ₁ ^ z₀) * (Φ₁ ^ (z - z₀))) x = (Φ₁ ^ z₀) x₀ at hm
          rw [← zpow_add] at hm
          have hs1 : z₀ + (z - z₀) = z := by omega
          rw [hs1] at hm
          exact hm
      have h0 : (Φ₀ ^ z) (θ x) = (Φ₀ ^ z₀) (θ x₀) ↔ (Φ₀ ^ (z - z₀)) (θ x) = θ x₀ := by
        constructor
        · intro heq
          have hm := congrArg (fun u => (Φ₀ ^ (-z₀)) u) heq
          change ((Φ₀ ^ (-z₀)) * (Φ₀ ^ z)) (θ x) = ((Φ₀ ^ (-z₀)) * (Φ₀ ^ z₀)) (θ x₀) at hm
          rw [← zpow_add, ← zpow_add] at hm
          have hs1 : -z₀ + z = z - z₀ := by omega
          have hs2 : -z₀ + z₀ = 0 := by omega
          rw [hs1, hs2, zpow_zero] at hm
          exact hm
        · intro heq
          have hm := congrArg (fun u => (Φ₀ ^ z₀) u) heq
          change ((Φ₀ ^ z₀) * (Φ₀ ^ (z - z₀))) (θ x) = (Φ₀ ^ z₀) (θ x₀) at hm
          rw [← zpow_add] at hm
          have hs1 : z₀ + (z - z₀) = z := by omega
          rw [hs1] at hm
          exact hm
      rw [h1, h0]
      exact hIso.2 x hx x₀ hx₀ (z - z₀) hsub
    have hw'Rem : w' ∈ Rem₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w', ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hyX, hyEq⟩
      have hbw : (Φ₁ ^ z₀) x₀ = y :=
        (hIso.2 x₀ hx₀ y hyX z₀ (by omega)).mpr (hv'_eq.trans hyEq.symm)
      rw [hxz₀] at hbw
      exact (Finset.mem_filter.mp hwRem).2 (hbw ▸ hyX)
    have hw'Near : w' ∈ Near₀ :=
      Finset.mem_filter.mpr ⟨hw'Rem, x₀, hx₀, z₀, hz₀Z, hv'_eq⟩
    refine ⟨w', ⟨hw'Near, hiff_all⟩, ?_⟩
    intro w'' ⟨_, hiff''⟩
    have hEq := (hiff'' x₀ hx₀ z₀ hz₀).mp hxz₀
    rw [hv'_eq] at hEq
    exact Prod.mk.inj hEq |>.2.symm
  let toNear : {w : Fin n // w ∈ Near₁} → {w' : Fin n // w' ∈ Near₀} :=
    fun w => ⟨Classical.choose (hNear₁_map w.1 w.2),
      (Classical.choose_spec (hNear₁_map w.1 w.2)).1.1⟩
  have htoNear_spec : ∀ (w : {w : Fin n // w ∈ Near₁}) (x : Bool × Fin n),
      x ∈ X → ∀ z : ℤ, z.natAbs ≤ D →
        ((Φ₁ ^ z) x = (b, w.1) ↔ (Φ₀ ^ z) (θ x) = (b, (toNear w).1)) :=
    fun w => (Classical.choose_spec (hNear₁_map w.1 w.2)).1.2
  have htoNear_bij : Function.Bijective toNear := by
    constructor
    · intro w₁ w₂ hEq
      rcases Finset.mem_filter.mp w₁.2 with ⟨_, x₁, hx₁, z₁, hz₁Z, hxz₁⟩
      have hz₁ : z₁.natAbs ≤ D := (hZset z₁).mp hz₁Z
      have h0 : (Φ₀ ^ z₁) (θ x₁) = (b, (toNear w₂).1) := by
        rw [← Subtype.ext_iff.mp hEq]
        exact (htoNear_spec w₁ x₁ hx₁ z₁ hz₁).mp hxz₁
      have h1 : (Φ₁ ^ z₁) x₁ = (b, w₂.1) :=
        (htoNear_spec w₂ x₁ hx₁ z₁ hz₁).mpr h0
      rw [hxz₁] at h1
      exact Subtype.ext (Prod.mk.inj h1).2
    · intro w'
      rcases Finset.mem_filter.mp w'.2 with ⟨hw'Rem, x₀, hx₀, z₀, hz₀Z, hxz₀⟩
      have hz₀ : z₀.natAbs ≤ D := (hZset z₀).mp hz₀Z
      let v : Bool × Fin n := (Φ₁ ^ z₀) x₀
      have hv_fst : v.1 = b := by
        have hcol := hΦ₁.zpow_fst_eq hΦ₀ (hIso.1 x₀ hx₀).symm z₀
        rw [hxz₀] at hcol
        exact hcol
      let w : Fin n := v.2
      have hv_eq : (Φ₁ ^ z₀) x₀ = (b, w) := Prod.ext hv_fst rfl
      have hwRem : w ∈ Rem₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        intro hmem
        have h0 : (Φ₀ ^ z₀) (θ x₀) = θ (b, w) :=
          (hIso.2 x₀ hx₀ (b, w) hmem z₀ (by omega)).mp hv_eq
        rw [hxz₀] at h0
        exact (Finset.mem_filter.mp hw'Rem).2
          (h0 ▸ Finset.mem_image_of_mem θ hmem)
      have hwNear : w ∈ Near₁ :=
        Finset.mem_filter.mpr ⟨hwRem, x₀, hx₀, z₀, hz₀Z, hv_eq⟩
      refine ⟨⟨w, hwNear⟩, Subtype.ext ?_⟩
      have h0 := (htoNear_spec ⟨w, hwNear⟩ x₀ hx₀ z₀ hz₀).mp hv_eq
      rw [hxz₀] at h0
      exact (Prod.mk.inj h0).2.symm
  let eNear : {w : Fin n // w ∈ Near₁} ≃ {w' : Fin n // w' ∈ Near₀} :=
    Equiv.ofBijective toNear htoNear_bij
  -- Complement ("far zone") cardinality equality `|Rem₁ \ Near₁| = |Rem₀ \ Near₀|`.
  have hRem_card : Rem₁.card = Rem₀.card := by
    let Xb := Finset.univ.filter (fun w : Fin n => (b, w) ∈ X)
    let Yb := Finset.univ.filter (fun w' : Fin n => (b, w') ∈ X.image θ)
    have hXb_eq : Rem₁ = Finset.univ \ Xb := by
      ext w; simp [Rem₁, Xb]
    have hYb_eq : Rem₀ = Finset.univ \ Yb := by
      ext w'; simp [Rem₀, Yb]
    have hXY_card : Xb.card = Yb.card := by
      refine Finset.card_bij (fun w _ => (θ (b, w)).2) ?_ ?_ ?_
      · intro w hw
        have hbw : (b, w) ∈ X := (Finset.mem_filter.mp hw).2
        have hfst : (θ (b, w)).1 = b := hIso.1 (b, w) hbw
        have hpair : (b, (θ (b, w)).2) = θ (b, w) := Prod.ext hfst.symm rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hpair]
        exact Finset.mem_image_of_mem θ hbw
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hbw₁ : (b, w₁) ∈ X := (Finset.mem_filter.mp hw₁).2
        have hbw₂ : (b, w₂) ∈ X := (Finset.mem_filter.mp hw₂).2
        have hθEq : θ (b, w₁) = θ (b, w₂) :=
          Prod.ext ((hIso.1 _ hbw₁).trans (hIso.1 _ hbw₂).symm) hEq
        exact (Prod.mk.inj (hIso.injOn hbw₁ hbw₂ hθEq)).2
      · intro w' hw'
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hw').2 with ⟨x, hxX, hxEq⟩
        have hxfst : x.1 = b := by
          have h1 := hIso.1 x hxX
          rw [hxEq] at h1
          exact h1.symm
        have hxpair : (b, x.2) = x := Prod.ext hxfst.symm rfl
        refine ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxpair.symm ▸ hxX⟩, ?_⟩
        rw [hxpair, hxEq]
    rw [hXb_eq, hYb_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), hXY_card]
  let Far₁ : Finset (Fin n) := Rem₁ \ Near₁
  let Far₀ : Finset (Fin n) := Rem₀ \ Near₀
  have hNear_sub₁ : Near₁ ⊆ Rem₁ := Finset.filter_subset _ _
  have hNear_sub₀ : Near₀ ⊆ Rem₀ := Finset.filter_subset _ _
  have hNear_card : Near₁.card = Near₀.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr eNear
  have hFar_card : Fintype.card {w : Fin n // w ∈ Far₁} =
      Fintype.card {w' : Fin n // w' ∈ Far₀} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have hs₁ := Finset.card_sdiff_add_card_eq_card hNear_sub₁
    have hs₀ := Finset.card_sdiff_add_card_eq_card hNear_sub₀
    dsimp only [Far₁, Far₀]
    omega
  let eFar : {w : Fin n // w ∈ Far₁} ≃ {w' : Fin n // w' ∈ Far₀} :=
    Fintype.equivOfCardEq hFar_card
  -- Glue `eNear` and `eFar` across `Rem₁ = Near₁ ⊔ Far₁`.
  let β : {w : Fin n // w ∈ Rem₁} ≃ {w' : Fin n // w' ∈ Rem₀} :=
    { toFun := fun w =>
        if hw : w.1 ∈ Near₁ then
          ⟨(eNear ⟨w.1, hw⟩).1, hNear_sub₀ (eNear ⟨w.1, hw⟩).2⟩
        else
          ⟨(eFar ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩).1,
            (Finset.mem_sdiff.mp (eFar ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩).2).1⟩
      invFun := fun w' =>
        if hw' : w'.1 ∈ Near₀ then
          ⟨(eNear.symm ⟨w'.1, hw'⟩).1, hNear_sub₁ (eNear.symm ⟨w'.1, hw'⟩).2⟩
        else
          ⟨(eFar.symm ⟨w'.1, Finset.mem_sdiff.mpr ⟨w'.2, hw'⟩⟩).1,
            (Finset.mem_sdiff.mp (eFar.symm ⟨w'.1, Finset.mem_sdiff.mpr ⟨w'.2, hw'⟩⟩).2).1⟩
      left_inv := fun w => by
        by_cases hw : w.1 ∈ Near₁
        · have hmem₀ : (eNear ⟨w.1, hw⟩).1 ∈ Near₀ := (eNear ⟨w.1, hw⟩).2
          simp only [hw, ↓reduceDIte, hmem₀]
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (eNear.symm_apply_apply ⟨w.1, hw⟩)
        · have hnot₀ : (eFar ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩).1 ∉ Near₀ :=
            (Finset.mem_sdiff.mp (eFar ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩).2).2
          simp only [hw, ↓reduceDIte, hnot₀]
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val
            (eFar.symm_apply_apply ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩)
      right_inv := fun w' => by
        by_cases hw' : w'.1 ∈ Near₀
        · have hmem₁ : (eNear.symm ⟨w'.1, hw'⟩).1 ∈ Near₁ := (eNear.symm ⟨w'.1, hw'⟩).2
          simp only [hw', ↓reduceDIte, hmem₁]
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (eNear.apply_symm_apply ⟨w'.1, hw'⟩)
        · have hnot₁ : (eFar.symm ⟨w'.1, Finset.mem_sdiff.mpr ⟨w'.2, hw'⟩⟩).1 ∉ Near₁ :=
            (Finset.mem_sdiff.mp (eFar.symm ⟨w'.1, Finset.mem_sdiff.mpr ⟨w'.2, hw'⟩⟩).2).2
          simp only [hw', ↓reduceDIte, hnot₁]
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val
            (eFar.apply_symm_apply ⟨w'.1, Finset.mem_sdiff.mpr ⟨w'.2, hw'⟩⟩) }
  -- Key displacement property of `β` against every `x ∈ X` and `|z| ≤ D`.
  have hβ_disp : ∀ (w : {w : Fin n // w ∈ Rem₁}) (x : Bool × Fin n),
      x ∈ X → ∀ z : ℤ, z.natAbs ≤ D →
        ((Φ₁ ^ z) x = (b, w.1) ↔ (Φ₀ ^ z) (θ x) = (b, (β w).1)) := by
    intro w x hx z hz
    by_cases hw : w.1 ∈ Near₁
    · have hβ_eq : (β w).1 = (toNear ⟨w.1, hw⟩).1 := by simp [β, hw, eNear]
      rw [hβ_eq]
      exact htoNear_spec ⟨w.1, hw⟩ x hx z hz
    · have hnot₀ : (β w).1 ∉ Near₀ := by
        have hβ_eq : (β w).1 = (eFar ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩).1 := by
          simp [β, hw]
        rw [hβ_eq]
        exact (Finset.mem_sdiff.mp (eFar ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩).2).2
      have hL : (Φ₁ ^ z) x ≠ (b, w.1) := fun hEq =>
        hw (Finset.mem_filter.mpr ⟨w.2, x, hx, z, (hZset z).mpr hz, hEq⟩)
      have hR : (Φ₀ ^ z) (θ x) ≠ (b, (β w).1) := fun hEq =>
        hnot₀ (Finset.mem_filter.mpr ⟨(β w).2, x, hx, z, (hZset z).mpr hz, hEq⟩)
      exact ⟨fun h => absurd h hL, fun h => absurd h hR⟩
  refine ⟨β, fun w => ?_⟩
  let θ' : Bool × Fin n → Bool × Fin n :=
    fun u => if u = (b, w.1) then (b, (β w).1) else θ u
  change LocalIsoOnSet Φ₁ Φ₀ D (insert (b, w.1) X) θ'
  have hw_notX : (b, w.1) ∉ X := (Finset.mem_filter.mp w.2).2
  have hθ'_onX : ∀ x ∈ X, θ' x = θ x := by
    intro x hx
    have hne : x ≠ (b, w.1) := fun h => hw_notX (h ▸ hx)
    simp [θ', hne]
  have hθ'_new : θ' (b, w.1) = (b, (β w).1) := by simp [θ']
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huX
    · rw [hθ'_new]
    · rw [hθ'_onX u huX, hIso.1 u huX]
  · intro u hu v hv z hz
    rcases Finset.mem_insert.mp hu with rfl | huX <;>
      rcases Finset.mem_insert.mp hv with rfl | hvX
    · -- (new, new)
      rw [hθ'_new]
      have hlt : z.natAbs < n := lt_of_le_of_lt hz hDn
      rw [hΦ₁.zpow_eq_self_iff (b, w.1) hlt, hΦ₀.zpow_eq_self_iff (b, (β w).1) hlt]
    · -- (new, old)
      rw [hθ'_new, hθ'_onX v hvX]
      have hflip₁ : (Φ₁ ^ z) (b, w.1) = v ↔ (Φ₁ ^ (-z)) v = (b, w.1) := by
        constructor
        · intro h; rw [← h]; change ((Φ₁ ^ (-z)) * (Φ₁ ^ z)) (b, w.1) = (b, w.1); simp
        · intro h; rw [← h]; change ((Φ₁ ^ z) * (Φ₁ ^ (-z))) v = v; simp
      have hflip₀ : (Φ₀ ^ z) (b, (β w).1) = θ v ↔ (Φ₀ ^ (-z)) (θ v) = (b, (β w).1) := by
        constructor
        · intro h; rw [← h]; change ((Φ₀ ^ (-z)) * (Φ₀ ^ z)) (b, (β w).1) = (b, (β w).1); simp
        · intro h; rw [← h]; change ((Φ₀ ^ z) * (Φ₀ ^ (-z))) (θ v) = θ v; simp
      rw [hflip₁, hflip₀]
      exact hβ_disp w v hvX (-z) (by simpa using hz)
    · -- (old, new)
      rw [hθ'_onX u huX, hθ'_new]
      exact hβ_disp w u huX z hz
    · -- (old, old)
      rw [hθ'_onX u huX, hθ'_onX v hvX]
      exact hIso.2 u huX v hvX z (by omega)

/-- Reindexing `InjTuple` along set equality `U = V`. -/
def injTupleCongr {n : ℕ} {U V : Finset (Fin n)} (hUV : U = V) (k : ℕ) :
    InjTuple U k ≃ InjTuple V k where
  toFun f := ⟨f.1, ⟨fun i => hUV ▸ f.2.1 i, f.2.2⟩⟩
  invFun g := ⟨g.1, ⟨fun i => hUV.symm ▸ g.2.1 i, g.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Head-tail decomposition `InjTuple U (k + 1) ≃ Σ w₀ : U, InjTuple (U.erase w₀) k`. -/
def injTupleSuccEquiv {n : ℕ} (U : Finset (Fin n)) (k : ℕ) :
    InjTuple U (k + 1) ≃ Σ w₀ : {u : Fin n // u ∈ U}, InjTuple (U.erase w₀.1) k where
  toFun f :=
    ⟨⟨f.1 0, f.2.1 0⟩,
      ⟨fun i => f.1 i.succ,
        ⟨fun i => Finset.mem_erase.mpr
          ⟨fun h => Fin.succ_ne_zero i (f.2.2 h), f.2.1 i.succ⟩,
         fun _ _ h => Fin.succ_inj.mp (f.2.2 h)⟩⟩⟩
  invFun s :=
    ⟨Fin.cases s.1.1 s.2.1,
      ⟨Fin.cases s.1.2 (fun i => Finset.mem_of_mem_erase (s.2.2.1 i)),
       by
         intro i₁ i₂
         refine Fin.cases ?_ (fun j₁ => ?_) i₁
         · refine Fin.cases (fun _ => rfl) (fun j₂ h => ?_) i₂
           exact absurd h.symm (Finset.mem_erase.mp (s.2.2.1 j₂)).1
         · refine Fin.cases (fun h => ?_) (fun j₂ h => ?_) i₂
           · exact absurd h (Finset.mem_erase.mp (s.2.2.1 j₁)).1
           · exact congrArg Fin.succ (s.2.2.2 h)⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv s := by
    rcases s with ⟨⟨u₀, hu₀⟩, ⟨g, hg⟩⟩
    rfl

/-- Telescoping `extend_localIso_one_vertex` across `k` distinct new vertices of color `b`. -/
lemma exists_injTuple_equiv_color {n : ℕ}
    {Φ₁ Φ₀ : Equiv.Perm (Bool × Fin n)}
    (hΦ₁ : GoodBipPerm n Φ₁) (hΦ₀ : GoodBipPerm n Φ₀) (b : Bool) :
    ∀ (k : ℕ) {D : ℕ}, 2 ^ k * D < n →
      ∀ {X : Finset (Bool × Fin n)} {θ : Bool × Fin n → Bool × Fin n},
        LocalIsoOnSet Φ₁ Φ₀ (2 ^ k * D) X θ →
        let U₁ := Finset.univ.filter (fun w : Fin n => (b, w) ∉ X)
        let U₀ := Finset.univ.filter (fun w' : Fin n => (b, w') ∉ X.image θ)
        ∃ (Ψ : InjTuple U₁ k ≃ InjTuple U₀ k)
          (θ_ext : InjTuple U₁ k → Bool × Fin n → Bool × Fin n),
          ∀ w : InjTuple U₁ k,
            (∀ x ∈ X, θ_ext w x = θ x) ∧
            (∀ i : Fin k, θ_ext w (b, w.1 i) = (b, (Ψ w).1 i)) ∧
            LocalIsoOnSet Φ₁ Φ₀ D
              (X ∪ Finset.univ.image (fun i : Fin k => (b, w.1 i))) (θ_ext w)
  | 0, D, _, X, θ, hIso => by
      classical
      intro U₁ U₀
      let empty₁ : InjTuple U₁ 0 :=
        ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
      let empty₀ : InjTuple U₀ 0 :=
        ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
      let Ψ : InjTuple U₁ 0 ≃ InjTuple U₀ 0 :=
        { toFun := fun _ => empty₀
          invFun := fun _ => empty₁
          left_inv := fun w => Subtype.ext (funext fun i => Fin.elim0 i)
          right_inv := fun w' => Subtype.ext (funext fun i => Fin.elim0 i) }
      refine ⟨Ψ, fun _ => θ, fun w => ⟨fun _ _ => rfl, fun i => Fin.elim0 i, ?_⟩⟩
      have hemp : (Finset.univ.image (fun i : Fin 0 => (b, w.1 i))) = ∅ := by simp
      rw [hemp, Finset.union_empty]
      simpa using hIso
  | k + 1, D, hDn, X, θ, hIso => by
      classical
      intro U₁ U₀
      have hpow : 2 ^ (k + 1) * D = 2 * (2 ^ k * D) := by
        rw [pow_succ']
        ring
      have hDn' : 2 ^ k * D < n := by omega
      have hIso' : LocalIsoOnSet Φ₁ Φ₀ (2 * (2 ^ k * D)) X θ := hpow ▸ hIso
      obtain ⟨β, hβ⟩ := extend_localIso_one_vertex hΦ₁ hΦ₀ hDn' hIso' b
      let X₁ : {u : Fin n // u ∈ U₁} → Finset (Bool × Fin n) :=
        fun w₀ => insert (b, w₀.1) X
      let θ₁ : {u : Fin n // u ∈ U₁} → Bool × Fin n → Bool × Fin n :=
        fun w₀ u => if u = (b, w₀.1) then (b, (β w₀).1) else θ u
      have hU₁_step : ∀ w₀ : {u : Fin n // u ∈ U₁},
          Finset.univ.filter (fun u : Fin n => (b, u) ∉ X₁ w₀) = U₁.erase w₀.1 := by
        intro w₀
        ext u
        simp only [X₁, U₁, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Prod.mk.injEq, true_and, not_or, Finset.mem_erase]
      have hU₀_step : ∀ w₀ : {u : Fin n // u ∈ U₁},
          Finset.univ.filter (fun u' : Fin n => (b, u') ∉ (X₁ w₀).image (θ₁ w₀)) =
            U₀.erase (β w₀).1 := by
        intro w₀
        have hw₀_notX : (b, w₀.1) ∉ X := (Finset.mem_filter.mp w₀.2).2
        have himg_eq : (X₁ w₀).image (θ₁ w₀) = insert (b, (β w₀).1) (X.image θ) := by
          ext v
          simp only [X₁, Finset.image_insert, Finset.mem_insert, Finset.mem_image]
          have hhead : θ₁ w₀ (b, w₀.1) = (b, (β w₀).1) := by simp [θ₁]
          rw [hhead]
          refine or_congr_right ⟨?_, ?_⟩
          · rintro ⟨x, hxX, rfl⟩
            have hne : x ≠ (b, w₀.1) := fun h => hw₀_notX (h ▸ hxX)
            exact ⟨x, hxX, by simp [θ₁, hne]⟩
          · rintro ⟨x, hxX, rfl⟩
            have hne : x ≠ (b, w₀.1) := fun h => hw₀_notX (h ▸ hxX)
            exact ⟨x, hxX, by simp [θ₁, hne]⟩
        ext u'
        simp only [himg_eq, U₀, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Prod.mk.injEq, true_and, not_or, Finset.mem_erase]
      have hrec := fun w₀ : {u : Fin n // u ∈ U₁} =>
        exists_injTuple_equiv_color hΦ₁ hΦ₀ b k hDn' (hβ w₀)
      let Ψ_tail : ∀ w₀ : {u : Fin n // u ∈ U₁},
          InjTuple (U₁.erase w₀.1) k ≃ InjTuple (U₀.erase (β w₀).1) k :=
        fun w₀ =>
          ((injTupleCongr (hU₁_step w₀).symm k).trans (Classical.choose (hrec w₀))).trans
            (injTupleCongr (hU₀_step w₀) k)
      let θ_tail : ∀ w₀ : {u : Fin n // u ∈ U₁},
          InjTuple (U₁.erase w₀.1) k → Bool × Fin n → Bool × Fin n :=
        fun w₀ wt =>
          (Classical.choose_spec (hrec w₀) |> Classical.choose)
            ((injTupleCongr (hU₁_step w₀).symm k) wt)
      have htail_spec : ∀ (w₀ : {u : Fin n // u ∈ U₁}) (wt : InjTuple (U₁.erase w₀.1) k),
          (∀ x ∈ X₁ w₀, θ_tail w₀ wt x = θ₁ w₀ x) ∧
          (∀ i : Fin k, θ_tail w₀ wt (b, wt.1 i) = (b, (Ψ_tail w₀ wt).1 i)) ∧
          LocalIsoOnSet Φ₁ Φ₀ D
            (X₁ w₀ ∪ Finset.univ.image (fun i : Fin k => (b, wt.1 i))) (θ_tail w₀ wt) := by
        intro w₀ wt
        exact (Classical.choose_spec (Classical.choose_spec (hrec w₀)))
          ((injTupleCongr (hU₁_step w₀).symm k) wt)
      let Ψ : InjTuple U₁ (k + 1) ≃ InjTuple U₀ (k + 1) :=
        ((injTupleSuccEquiv U₁ k).trans (Equiv.sigmaCongr β Ψ_tail)).trans
          (injTupleSuccEquiv U₀ k).symm
      let θ_ext : InjTuple U₁ (k + 1) → Bool × Fin n → Bool × Fin n :=
        fun w =>
          let s := injTupleSuccEquiv U₁ k w
          θ_tail s.1 s.2
      refine ⟨Ψ, θ_ext, fun w => ?_⟩
      let s := injTupleSuccEquiv U₁ k w
      obtain ⟨honX₁, hnew_tail, hIso_final⟩ := htail_spec s.1 s.2
      have hw₀_notX : (b, s.1.1) ∉ X := (Finset.mem_filter.mp s.1.2).2
      refine ⟨?_, ?_, ?_⟩
      · intro x hxX
        have hxX₁ : x ∈ X₁ s.1 := Finset.mem_insert_of_mem hxX
        have hne : x ≠ (b, s.1.1) := fun h => hw₀_notX (h ▸ hxX)
        change θ_tail s.1 s.2 x = θ x
        rw [honX₁ x hxX₁]
        simp [θ₁, hne]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change θ_tail s.1 s.2 (b, s.1.1) = (b, (β s.1).1)
          rw [honX₁ (b, s.1.1) (Finset.mem_insert_self _ _)]
          simp [θ₁]
        · change θ_tail s.1 s.2 (b, s.2.1 j) = (b, (Ψ_tail s.1 s.2).1 j)
          exact hnew_tail j
      · have hset_eq :
            X₁ s.1 ∪ Finset.univ.image (fun j : Fin k => (b, s.2.1 j)) =
              X ∪ Finset.univ.image (fun i : Fin (k + 1) => (b, w.1 i)) := by
          ext v
          simp only [X₁, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro ((rfl | hvX) | ⟨j, rfl⟩)
            · exact Or.inr ⟨0, rfl⟩
            · exact Or.inl hvX
            · exact Or.inr ⟨j.succ, rfl⟩
          · rintro (hvX | ⟨i, rfl⟩)
            · exact Or.inl (Or.inr hvX)
            · refine Fin.cases ?_ (fun j => ?_) i
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨j, rfl⟩
        rw [← hset_eq]
        exact hIso_final

/-- **Two-color telescoping tuple correspondence (`Left × Right`):**
Starting from `LocalIsoOnSet Φ₁ Φ₀ (2 ^ (a + c) * D) (bipSet SL SR) id` (with
`2 ^ (a + c) * D < n`), there is a bijection `Ψ` on
`InjTuple (Finset.univ \ SL) a × InjTuple (Finset.univ \ SR) c` such that any pair of
`BipSymGroup n` permutations `π₁, π₀` fixing `(SL, SR)` and sending `(baseL, baseR)` to
`p` and `Ψ p` respectively conjugates `(Φ₁, Φ₀)` to a pair satisfying
`LocalIsoOnSet _ _ D (bipSet SL' SR') id` whenever `SL' ⊆ SL ∪ image baseL` and
`SR' ⊆ SR ∪ image baseR`. -/
lemma exists_bip_injTuple_equiv {n : ℕ}
    {σ₁ τ₁ σ₀ τ₀ : Equiv.Perm (Fin n)}
    (hΦ₁ : GoodBipPerm n (stepPerm σ₁ τ₁))
    (hΦ₀ : GoodBipPerm n (stepPerm σ₀ τ₀))
    {SL SR : Finset (Fin n)} {a c D : ℕ}
    (hDn : 2 ^ (a + c) * D < n)
    (hIso : LocalIsoOnSet (stepPerm σ₁ τ₁) (stepPerm σ₀ τ₀)
      (2 ^ (a + c) * D) (bipSet SL SR) id) :
    ∃ Ψ : (InjTuple (Finset.univ \ SL) a × InjTuple (Finset.univ \ SR) c) ≃
          (InjTuple (Finset.univ \ SL) a × InjTuple (Finset.univ \ SR) c),
      ∀ (p : InjTuple (Finset.univ \ SL) a × InjTuple (Finset.univ \ SR) c)
        (baseL : Fin a → Fin n) (baseR : Fin c → Fin n)
        {SL' SR' : Finset (Fin n)},
        SL' ⊆ SL ∪ Finset.univ.image baseL →
        SR' ⊆ SR ∪ Finset.univ.image baseR →
        ∀ (π₁ π₀ : BipSymGroup n),
          (∀ i ∈ SL, π₁.1 i = i) → (∀ j ∈ SR, π₁.2 j = j) →
          (∀ i ∈ SL, π₀.1 i = i) → (∀ j ∈ SR, π₀.2 j = j) →
          (∀ t : Fin a, π₁.1 (baseL t) = p.1.1 t) →
          (∀ t : Fin c, π₁.2 (baseR t) = p.2.1 t) →
          (∀ t : Fin a, π₀.1 (baseL t) = (Ψ p).1.1 t) →
          (∀ t : Fin c, π₀.2 (baseR t) = (Ψ p).2.1 t) →
          LocalIsoOnSet
            (stepPerm (π₁.2⁻¹ * σ₁ * π₁.1) (π₁.1⁻¹ * τ₁ * π₁.2))
            (stepPerm (π₀.2⁻¹ * σ₀ * π₀.1) (π₀.1⁻¹ * τ₀ * π₀.2))
            D (bipSet SL' SR') id := by
  classical
  let Φ₁ := stepPerm σ₁ τ₁
  let Φ₀ := stepPerm σ₀ τ₀
  have hpow_ac : 2 ^ (a + c) * D = 2 ^ a * (2 ^ c * D) := by rw [pow_add, mul_assoc]
  have hDnL : 2 ^ a * (2 ^ c * D) < n := hpow_ac ▸ hDn
  have hIsoL : LocalIsoOnSet Φ₁ Φ₀ (2 ^ a * (2 ^ c * D)) (bipSet SL SR) id :=
    hpow_ac ▸ hIso
  obtain ⟨ΨL_raw, θL_raw, hL_spec⟩ :=
    exists_injTuple_equiv_color hΦ₁ hΦ₀ false a hDnL hIsoL
  have hUL₁ : Finset.univ.filter (fun w : Fin n => (false, w) ∉ bipSet SL SR) =
      Finset.univ \ SL := by
    ext w; simp [mem_bipSet_false]
  have hUL₀ : Finset.univ.filter (fun w' : Fin n => (false, w') ∉ (bipSet SL SR).image id) =
      Finset.univ \ SL := by
    ext w'; simp [mem_bipSet_false]
  let ΨL : InjTuple (Finset.univ \ SL) a ≃ InjTuple (Finset.univ \ SL) a :=
    ((injTupleCongr hUL₁.symm a).trans ΨL_raw).trans (injTupleCongr hUL₀ a)
  let θL : InjTuple (Finset.univ \ SL) a → Bool × Fin n → Bool × Fin n :=
    fun wL => θL_raw (injTupleCongr hUL₁.symm a wL)
  let XL : InjTuple (Finset.univ \ SL) a → Finset (Bool × Fin n) :=
    fun wL => bipSet SL SR ∪ Finset.univ.image (fun t : Fin a => (false, wL.1 t))
  have hXL_spec : ∀ wL : InjTuple (Finset.univ \ SL) a,
      (∀ x ∈ bipSet SL SR, θL wL x = x) ∧
      (∀ t : Fin a, θL wL (false, wL.1 t) = (false, (ΨL wL).1 t)) ∧
      LocalIsoOnSet Φ₁ Φ₀ (2 ^ c * D) (XL wL) (θL wL) := by
    intro wL
    exact hL_spec (injTupleCongr hUL₁.symm a wL)
  have hDnR : 2 ^ c * D < n := by
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have hle : 1 * (2 ^ c * D) ≤ 2 ^ a * (2 ^ c * D) := Nat.mul_le_mul_right _ h1
    omega
  have hUR₁ : ∀ wL : InjTuple (Finset.univ \ SL) a,
      Finset.univ.filter (fun w : Fin n => (true, w) ∉ XL wL) = Finset.univ \ SR := by
    intro wL
    ext w
    simp [XL, mem_bipSet_true]
  have hUR₀ : ∀ wL : InjTuple (Finset.univ \ SL) a,
      Finset.univ.filter (fun w' : Fin n => (true, w') ∉ (XL wL).image (θL wL)) =
        Finset.univ \ SR := by
    intro wL
    obtain ⟨hon0, hnew0, hIso0⟩ := hXL_spec wL
    ext w'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_sdiff]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨x, hxXL, hxEq⟩
      have hcol : x.1 = true := by
        have h1 := hIso0.1 x hxXL
        rw [hxEq] at h1
        exact h1.symm
      rcases Finset.mem_union.mp hxXL with hx0 | hxIm
      · rw [hon0 x hx0] at hxEq
        rw [hxEq] at hx0
        exact mem_bipSet_true.mp hx0
      · rcases Finset.mem_image.mp hxIm with ⟨t, _, htEq⟩
        rw [← htEq] at hcol
        exact Bool.noConfusion hcol
    · intro hw'SR
      have hmem : (true, w') ∈ XL wL :=
        Finset.mem_union_left _ (mem_bipSet_true.mpr hw'SR)
      exact ⟨(true, w'), hmem, hon0 _ (mem_bipSet_true.mpr hw'SR)⟩
  have hR_all := fun wL : InjTuple (Finset.univ \ SL) a =>
    exists_injTuple_equiv_color hΦ₁ hΦ₀ true c hDnR (hXL_spec wL).2.2
  let ΨR : ∀ _wL : InjTuple (Finset.univ \ SL) a,
      InjTuple (Finset.univ \ SR) c ≃ InjTuple (Finset.univ \ SR) c :=
    fun wL =>
      ((injTupleCongr (hUR₁ wL).symm c).trans (Classical.choose (hR_all wL))).trans
        (injTupleCongr (hUR₀ wL) c)
  let θR : ∀ wL : InjTuple (Finset.univ \ SL) a,
      InjTuple (Finset.univ \ SR) c → Bool × Fin n → Bool × Fin n :=
    fun wL wR =>
      (Classical.choose_spec (hR_all wL) |> Classical.choose)
        (injTupleCongr (hUR₁ wL).symm c wR)
  have hR_spec : ∀ (wL : InjTuple (Finset.univ \ SL) a) (wR : InjTuple (Finset.univ \ SR) c),
      (∀ x ∈ XL wL, θR wL wR x = θL wL x) ∧
      (∀ t : Fin c, θR wL wR (true, wR.1 t) = (true, (ΨR wL wR).1 t)) ∧
      LocalIsoOnSet Φ₁ Φ₀ D
        (XL wL ∪ Finset.univ.image (fun t : Fin c => (true, wR.1 t))) (θR wL wR) := by
    intro wL wR
    exact (Classical.choose_spec (Classical.choose_spec (hR_all wL)))
      (injTupleCongr (hUR₁ wL).symm c wR)
  let Ψ : (InjTuple (Finset.univ \ SL) a × InjTuple (Finset.univ \ SR) c) ≃
          (InjTuple (Finset.univ \ SL) a × InjTuple (Finset.univ \ SR) c) :=
    { toFun := fun p => (ΨL p.1, ΨR p.1 p.2)
      invFun := fun q => (ΨL.symm q.1, (ΨR (ΨL.symm q.1)).symm q.2)
      left_inv := fun ⟨wL, wR⟩ =>
        Prod.ext (ΨL.symm_apply_apply wL) (by
          dsimp only
          rw [ΨL.symm_apply_apply wL]
          exact (ΨR wL).symm_apply_apply wR)
      right_inv := fun ⟨wL', wR'⟩ =>
        Prod.ext (ΨL.apply_symm_apply wL') ((ΨR (ΨL.symm wL')).apply_symm_apply wR') }
  refine ⟨Ψ, fun p baseL baseR {SL' SR'} hSL' hSR' π₁ π₀
      hπ₁L hπ₁R hπ₀L hπ₀R hb₁L hb₁R hb₀L hb₀R => ?_⟩
  rcases p with ⟨wL, wR⟩
  obtain ⟨hon0, hnewL, _⟩ := hXL_spec wL
  obtain ⟨honXL, hnewR, hIso_full⟩ := hR_spec wL wR
  let Xfull := XL wL ∪ Finset.univ.image (fun t : Fin c => (true, wR.1 t))
  let θfull := θR wL wR
  -- Every vertex `v ∈ bipSet SL' SR'` maps under `bipVertexPerm π₁` into `Xfull`, and
  -- `θfull (bipVertexPerm π₁ v) = bipVertexPerm π₀ v`.
  have hv_map : ∀ v ∈ bipSet SL' SR',
      bipVertexPerm π₁ v ∈ Xfull ∧ θfull (bipVertexPerm π₁ v) = bipVertexPerm π₀ v := by
    rintro ⟨b, idx⟩ hv
    cases b
    · have hidx : idx ∈ SL' := mem_bipSet_false.mp hv
      rcases Finset.mem_union.mp (hSL' hidx) with hiSL | hiBase
      · simp only [bipVertexPerm, Equiv.coe_fn_mk, hπ₁L idx hiSL, hπ₀L idx hiSL]
        have hmem0 : (false, idx) ∈ bipSet SL SR := mem_bipSet_false.mpr hiSL
        have hmemXL : (false, idx) ∈ XL wL := Finset.mem_union_left _ hmem0
        refine ⟨Finset.mem_union_left _ hmemXL, ?_⟩
        change θR wL wR (false, idx) = (false, idx)
        rw [honXL _ hmemXL, hon0 _ hmem0]
      · rcases Finset.mem_image.mp hiBase with ⟨t, _, rfl⟩
        simp only [bipVertexPerm, Equiv.coe_fn_mk, hb₁L t, hb₀L t]
        have hmemXL : (false, wL.1 t) ∈ XL wL :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
        refine ⟨Finset.mem_union_left _ hmemXL, ?_⟩
        change θR wL wR (false, wL.1 t) = (false, (ΨL wL).1 t)
        rw [honXL _ hmemXL, hnewL t]
    · have hidx : idx ∈ SR' := mem_bipSet_true.mp hv
      rcases Finset.mem_union.mp (hSR' hidx) with hjSR | hjBase
      · simp only [bipVertexPerm, Equiv.coe_fn_mk, hπ₁R idx hjSR, hπ₀R idx hjSR]
        have hmem0 : (true, idx) ∈ bipSet SL SR := mem_bipSet_true.mpr hjSR
        have hmemXL : (true, idx) ∈ XL wL := Finset.mem_union_left _ hmem0
        refine ⟨Finset.mem_union_left _ hmemXL, ?_⟩
        change θR wL wR (true, idx) = (true, idx)
        rw [honXL _ hmemXL, hon0 _ hmem0]
      · rcases Finset.mem_image.mp hjBase with ⟨t, _, rfl⟩
        simp only [bipVertexPerm, Equiv.coe_fn_mk, hb₁R t, hb₀R t]
        have hmemFull : (true, wR.1 t) ∈ Xfull :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
        refine ⟨hmemFull, ?_⟩
        change θR wL wR (true, wR.1 t) = (true, (ΨR wL wR).1 t)
        exact hnewR t
  refine ⟨fun _ _ => rfl, ?_⟩
  intro x hx y hy z hz
  obtain ⟨hx1_mem, hx_eq⟩ := hv_map x hx
  obtain ⟨hy1_mem, hy_eq⟩ := hv_map y hy
  rw [stepPerm_conj, stepPerm_conj, zpow_conj_apply, zpow_conj_apply]
  dsimp only [id]
  have hcancel₁ :
      (bipVertexPerm π₁)⁻¹ ((Φ₁ ^ z) (bipVertexPerm π₁ x)) = y ↔
        (Φ₁ ^ z) (bipVertexPerm π₁ x) = bipVertexPerm π₁ y := by
    constructor
    · intro h; rw [← h]; change _ = (bipVertexPerm π₁ * (bipVertexPerm π₁)⁻¹) _; simp
    · intro h; rw [h]; change ((bipVertexPerm π₁)⁻¹ * bipVertexPerm π₁) _ = _; simp
  have hcancel₀ :
      (bipVertexPerm π₀)⁻¹ ((Φ₀ ^ z) (bipVertexPerm π₀ x)) = y ↔
        (Φ₀ ^ z) (bipVertexPerm π₀ x) = bipVertexPerm π₀ y := by
    constructor
    · intro h; rw [← h]; change _ = (bipVertexPerm π₀ * (bipVertexPerm π₀)⁻¹) _; simp
    · intro h; rw [h]; change ((bipVertexPerm π₀)⁻¹ * bipVertexPerm π₀) _ = _; simp
  rw [hcancel₁, hcancel₀, ← hx_eq, ← hy_eq]
  exact hIso_full.2 _ hx1_mem _ hy1_mem z hz

/-! ## 5. Circuit automorphisms, gate supports, and bounded-depth evaluation theorem -/

/-- `σ ∈ Sym(C.Gate)` is a DAG automorphism of `C` extending variable map `f : Z → Z`. -/
def IsCircuitAuto {Z F : Type*} (C : AlgebraicCircuit Z F)
    (f : Z → Z) (σ : Equiv.Perm C.Gate) : Prop :=
  (∀ u v : C.Gate, (σ u, σ v) ∈ C.wires ↔ (u, v) ∈ C.wires) ∧
  (∀ g : C.Gate, C.label (σ g) = (C.label g).mapVar f)

lemma IsCircuitAuto.one {Z F : Type*} (C : AlgebraicCircuit Z F) :
    IsCircuitAuto C id 1 := by
  refine ⟨fun _ _ => Iff.rfl, fun g => ?_⟩
  change C.label g = (C.label g).mapVar id
  cases C.label g <;> rfl

lemma IsCircuitAuto.mul {Z F : Type*} {C : AlgebraicCircuit Z F}
    {f₁ f₂ : Z → Z} {σ₁ σ₂ : Equiv.Perm C.Gate}
    (h₁ : IsCircuitAuto C f₁ σ₁) (h₂ : IsCircuitAuto C f₂ σ₂) :
    IsCircuitAuto C (f₁ ∘ f₂) (σ₁ * σ₂) := by
  refine ⟨fun u v => (h₁.1 (σ₂ u) (σ₂ v)).trans (h₂.1 u v), fun g => ?_⟩
  simp only [Equiv.Perm.mul_apply, h₁.2 (σ₂ g), h₂.2 g]
  cases C.label g <;> rfl

lemma IsCircuitAuto.inv_bipSymMap {n : ℕ}
    {C : AlgebraicCircuit (BipVar n ⊕ BijTraceAxiomIdx n) ℚ}
    {π : BipSymGroup n} {σ : Equiv.Perm C.Gate}
    (h : IsCircuitAuto C (bipSymMap π) σ) :
    IsCircuitAuto C (bipSymMap π⁻¹) σ⁻¹ := by
  have hcomp : bipSymMap π⁻¹ ∘ bipSymMap π = id := by
    rw [← bipSymMap_mul, inv_mul_cancel, bipSymMap_one]
  refine ⟨fun u v => ?_, fun g => ?_⟩
  · have h1 := h.1 (σ⁻¹ u) (σ⁻¹ v)
    have hu : σ (σ⁻¹ u) = u := by change (σ * σ⁻¹) u = u; simp
    have hv : σ (σ⁻¹ v) = v := by change (σ * σ⁻¹) v = v; simp
    rw [hu, hv] at h1
    exact h1.symm
  · have h2 := h.2 (σ⁻¹ g)
    have hg : σ (σ⁻¹ g) = g := by change (σ * σ⁻¹) g = g; simp
    rw [hg] at h2
    have hmap := congrArg (GateLabel.mapVar (bipSymMap π⁻¹)) h2
    rw [hmap]
    cases C.label (σ⁻¹ g) with
    | add => rfl
    | mul => rfl
    | const c => rfl
    | var z =>
        simp only [GateLabel.mapVar]
        exact congrArg GateLabel.var (congrFun hcomp z).symm

lemma IsCircuitAuto.fix_output {Z F : Type*} {C : AlgebraicCircuit Z F}
    {f : Z → Z} {σ : Equiv.Perm C.Gate} (h : IsCircuitAuto C f σ) :
    σ C.output = C.output := by
  refine (C.unique_output (σ C.output)).mp fun v hv => ?_
  have hv_eq : σ (σ⁻¹ v) = v := by change (σ * σ⁻¹) v = v; simp
  rw [← hv_eq, h.1] at hv
  exact (C.unique_output C.output).mpr rfl (σ⁻¹ v) hv

/-- Every circuit automorphism `(f, σ)` acts equivariantly on `C.evalGate`. -/
lemma evalGate_of_isCircuitAuto {Z F : Type*} [CommRing F]
    {C : AlgebraicCircuit Z F} {f : Z → Z} {σ : Equiv.Perm C.Gate}
    (h : IsCircuitAuto C f σ) (g : C.Gate) :
    C.evalGate (σ g) = MvPolynomial.rename f (C.evalGate g) := by
  refine C.wires_wf.induction
    (C := fun u => C.evalGate (σ u) = MvPolynomial.rename f (C.evalGate u)) g fun u ih => ?_
  rw [C.evalGate_eq (σ u), C.evalGate_eq u, h.2 u]
  cases hlab : C.label u with
  | var z => simp [GateLabel.mapVar]
  | const c => simp [GateLabel.mapVar]
  | add =>
      dsimp only [GateLabel.mapVar]
      rw [Finset.sum_attach (C.inChildren (σ u)) C.evalGate,
          Finset.sum_attach (C.inChildren u) C.evalGate, map_sum]
      refine (Finset.sum_bij (fun w _ => σ w) ?_ ?_ ?_ ?_).symm
      · intro w hw
        exact (C.mem_inChildren _ _).mpr ((h.1 w u).mpr ((C.mem_inChildren _ _).mp hw))
      · intro w₁ _ w₂ _ hEq; exact σ.injective hEq
      · intro w' hw'
        have hw'_wire : (w', σ u) ∈ C.wires := (C.mem_inChildren _ _).mp hw'
        have hcan : σ (σ⁻¹ w') = w' := by change (σ * σ⁻¹) w' = w'; simp
        rw [← hcan, h.1] at hw'_wire
        exact ⟨σ⁻¹ w', (C.mem_inChildren _ _).mpr hw'_wire, hcan⟩
      · intro w hw
        exact (ih w ((C.mem_inChildren _ _).mp hw)).symm
  | mul =>
      dsimp only [GateLabel.mapVar]
      rw [Finset.prod_attach (C.inChildren (σ u)) C.evalGate,
          Finset.prod_attach (C.inChildren u) C.evalGate, map_prod]
      refine (Finset.prod_bij (fun w _ => σ w) ?_ ?_ ?_ ?_).symm
      · intro w hw
        exact (C.mem_inChildren _ _).mpr ((h.1 w u).mpr ((C.mem_inChildren _ _).mp hw))
      · intro w₁ _ w₂ _ hEq; exact σ.injective hEq
      · intro w' hw'
        have hw'_wire : (w', σ u) ∈ C.wires := (C.mem_inChildren _ _).mp hw'
        have hcan : σ (σ⁻¹ w') = w' := by change (σ * σ⁻¹) w' = w'; simp
        rw [← hcan, h.1] at hw'_wire
        exact ⟨σ⁻¹ w', (C.mem_inChildren _ _).mpr hw'_wire, hcan⟩
      · intro w hw
        exact (ih w ((C.mem_inChildren _ _).mp hw)).symm

/-- Left factor gate-stabilizer subgroup `H_L(g) ≤ Sym_n` of index `≤ C.size`. -/
def gateGroupL {n : ℕ}
    (C : AlgebraicCircuit (BipVar n ⊕ BijTraceAxiomIdx n) ℚ)
    (hsym : ∀ π : BipSymGroup n, C.ExtendsToAutomorphism (bipSymMap π))
    (g : C.Gate) : BoundedIndexPermGroup n C.size where
  mem α := ∃ σ : Equiv.Perm C.Gate, IsCircuitAuto C (bipSymMap (α, 1)) σ ∧ σ g = g
  one_mem := ⟨1, by rw [show ((1 : Equiv.Perm (Fin n)), (1 : Equiv.Perm (Fin n))) = 1 from rfl,
    bipSymMap_one]; exact IsCircuitAuto.one C, rfl⟩
  mul_mem := by
    rintro a b ⟨σ₁, h₁, hf₁⟩ ⟨σ₂, h₂, hf₂⟩
    refine ⟨σ₁ * σ₂, ?_, by simp [Equiv.Perm.mul_apply, hf₂, hf₁]⟩
    have hmul_pair : ((a * b, (1 : Equiv.Perm (Fin n))) : BipSymGroup n) = (a, 1) * (b, 1) := by
      ext <;> simp
    rw [hmul_pair, bipSymMap_mul]
    exact h₁.mul h₂
  inv_mem := by
    rintro a ⟨σ, h, hf⟩
    have hinv_g : σ⁻¹ g = g := σ.injective (by change (σ * σ⁻¹) g = σ g; simp [hf])
    refine ⟨σ⁻¹, ?_, hinv_g⟩
    have hinv_pair : ((a⁻¹, (1 : Equiv.Perm (Fin n))) : BipSymGroup n) = (a, 1)⁻¹ := by
      ext <;> simp
    rw [hinv_pair]
    exact h.inv_bipSymMap
  exists_coset_collision := by
    intro ι _ hcard f
    let Φ : ι → Equiv.Perm C.Gate := fun i => Classical.choose (hsym (f i, 1))
    have hΦ : ∀ i : ι, IsCircuitAuto C (bipSymMap (f i, 1)) (Φ i) :=
      fun i => Classical.choose_spec (hsym (f i, 1))
    have hlt : Fintype.card C.Gate < Fintype.card ι := hcard
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => Φ i g) hlt
    refine ⟨i, j, hij, (Φ i)⁻¹ * Φ j, ?_, ?_⟩
    · have hpair : (((f i)⁻¹ * f j, (1 : Equiv.Perm (Fin n))) : BipSymGroup n) =
          (f i, 1)⁻¹ * (f j, 1) := by ext <;> simp
      rw [hpair, bipSymMap_mul]
      exact (hΦ i).inv_bipSymMap.mul (hΦ j)
    · simp only [Equiv.Perm.mul_apply, ← heq]
      change ((Φ i)⁻¹ * Φ i) g = g
      simp

/-- Right factor gate-stabilizer subgroup `H_R(g) ≤ Sym_n` of index `≤ C.size`. -/
def gateGroupR {n : ℕ}
    (C : AlgebraicCircuit (BipVar n ⊕ BijTraceAxiomIdx n) ℚ)
    (hsym : ∀ π : BipSymGroup n, C.ExtendsToAutomorphism (bipSymMap π))
    (g : C.Gate) : BoundedIndexPermGroup n C.size where
  mem β := ∃ σ : Equiv.Perm C.Gate, IsCircuitAuto C (bipSymMap (1, β)) σ ∧ σ g = g
  one_mem := ⟨1, by rw [show ((1 : Equiv.Perm (Fin n)), (1 : Equiv.Perm (Fin n))) = 1 from rfl,
    bipSymMap_one]; exact IsCircuitAuto.one C, rfl⟩
  mul_mem := by
    rintro a b ⟨σ₁, h₁, hf₁⟩ ⟨σ₂, h₂, hf₂⟩
    refine ⟨σ₁ * σ₂, ?_, by simp [Equiv.Perm.mul_apply, hf₂, hf₁]⟩
    have hmul_pair : (((1 : Equiv.Perm (Fin n)), a * b) : BipSymGroup n) = (1, a) * (1, b) := by
      ext <;> simp
    rw [hmul_pair, bipSymMap_mul]
    exact h₁.mul h₂
  inv_mem := by
    rintro a ⟨σ, h, hf⟩
    have hinv_g : σ⁻¹ g = g := σ.injective (by change (σ * σ⁻¹) g = σ g; simp [hf])
    refine ⟨σ⁻¹, ?_, hinv_g⟩
    have hinv_pair : (((1 : Equiv.Perm (Fin n)), a⁻¹) : BipSymGroup n) = (1, a)⁻¹ := by
      ext <;> simp
    rw [hinv_pair]
    exact h.inv_bipSymMap
  exists_coset_collision := by
    intro ι _ hcard f
    let Φ : ι → Equiv.Perm C.Gate := fun i => Classical.choose (hsym (1, f i))
    have hΦ : ∀ i : ι, IsCircuitAuto C (bipSymMap (1, f i)) (Φ i) :=
      fun i => Classical.choose_spec (hsym (1, f i))
    have hlt : Fintype.card C.Gate < Fintype.card ι := hcard
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => Φ i g) hlt
    refine ⟨i, j, hij, (Φ i)⁻¹ * Φ j, ?_, ?_⟩
    · have hpair : (((1 : Equiv.Perm (Fin n)), (f i)⁻¹ * f j) : BipSymGroup n) =
          (1, f i)⁻¹ * (1, f j) := by ext <;> simp
      rw [hpair, bipSymMap_mul]
      exact (hΦ i).inv_bipSymMap.mul (hΦ j)
    · simp only [Equiv.Perm.mul_apply, ← heq]
      change ((Φ i)⁻¹ * Φ i) g = g
      simp

private lemma pow_two_lt_dimN_of_hBall {n Δ p : ℕ}
    (hp : 1 ≤ p) (hBall : 16 * p * 3 ^ (2 * p * Δ + 1) ≤ n) :
    2 ^ (2 * p * Δ + 1) < n ∧ 4 * p ≤ n := by
  have h23 : 2 ^ (2 * p * Δ + 1) < 3 ^ (2 * p * Δ + 1) :=
    Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
  have h3pos : 1 ≤ 3 ^ (2 * p * Δ + 1) := Nat.one_le_pow _ 3 (by decide)
  have h16 : 1 ≤ 16 * p := by omega
  have h1 : 3 ^ (2 * p * Δ + 1) ≤ 16 * p * 3 ^ (2 * p * Δ + 1) := by
    simpa using Nat.mul_le_mul_right (3 ^ (2 * p * Δ + 1)) h16
  have h2 : 16 * p ≤ 16 * p * 3 ^ (2 * p * Δ + 1) := by
    simpa using Nat.mul_le_mul_left (16 * p) h3pos
  omega

/-- Inductive step at an internal gate `g`: given `suppL, suppR : C.Gate → Finset (Fin n)` of
cardinality `< p` admitting all outside `3`-cycles, if every child `u ∈ C.inChildren g` satisfies
the depth-`d` local-isomorphism evaluation hypothesis, then `C.inChildren g` has identical
element sums and element products under `permPairAssign σ₁ τ₁` and `permPairAssign σ₀ τ₀`. -/
private lemma inChildren_sum_and_prod_eq {n p Dnext : ℕ}
    (h4p : 4 * p ≤ n)
    (C : AlgebraicCircuit (BipVar n ⊕ BijTraceAxiomIdx n) ℚ)
    (hsym : ∀ π : BipSymGroup n, C.ExtendsToAutomorphism (bipSymMap π))
    (suppL suppR : C.Gate → Finset (Fin n))
    (hsuppL_card : ∀ u : C.Gate, (suppL u).card < p)
    (hsuppR_card : ∀ u : C.Gate, (suppR u).card < p)
    (hsuppL_3 : ∀ (u : C.Gate) {x y z : Fin n},
      x ∉ suppL u → y ∉ suppL u → z ∉ suppL u →
      x ≠ y → x ≠ z → y ≠ z → (gateGroupL C hsym u).mem (threeCycle x y z))
    (hsuppR_3 : ∀ (u : C.Gate) {x y z : Fin n},
      x ∉ suppR u → y ∉ suppR u → z ∉ suppR u →
      x ≠ y → x ≠ z → y ≠ z → (gateGroupR C hsym u).mem (threeCycle x y z))
    (g : C.Gate)
    (hExp_n : 2 ^ (2 * p) * Dnext < n)
    {σ₁ τ₁ σ₀ τ₀ : Equiv.Perm (Fin n)}
    (hΦ₁ : GoodBipPerm n (stepPerm σ₁ τ₁))
    (hΦ₀ : GoodBipPerm n (stepPerm σ₀ τ₀))
    (hIso : LocalIsoOnSet (stepPerm σ₁ τ₁) (stepPerm σ₀ τ₀) (2 ^ (2 * p) * Dnext)
      (bipSet (suppL g) (suppR g)) id)
    (hchild_ih : ∀ u ∈ C.inChildren g,
      ∀ {σ₁' τ₁' σ₀' τ₀' : Equiv.Perm (Fin n)},
        GoodBipPerm n (stepPerm σ₁' τ₁') →
        GoodBipPerm n (stepPerm σ₀' τ₀') →
        LocalIsoOnSet (stepPerm σ₁' τ₁') (stepPerm σ₀' τ₀') Dnext
          (bipSet (suppL u) (suppR u)) id →
        MvPolynomial.aeval (permPairAssign σ₁' τ₁') (C.evalGate u) =
          MvPolynomial.aeval (permPairAssign σ₀' τ₀') (C.evalGate u)) :
    (∑ u ∈ C.inChildren g, MvPolynomial.aeval (permPairAssign σ₁ τ₁) (C.evalGate u)) =
      (∑ u ∈ C.inChildren g, MvPolynomial.aeval (permPairAssign σ₀ τ₀) (C.evalGate u)) ∧
    (∏ u ∈ C.inChildren g, MvPolynomial.aeval (permPairAssign σ₁ τ₁) (C.evalGate u)) =
      (∏ u ∈ C.inChildren g, MvPolynomial.aeval (permPairAssign σ₀ τ₀) (C.evalGate u)) := by
  classical
  let eval₁ : C.Gate → ℚ := fun u => MvPolynomial.aeval (permPairAssign σ₁ τ₁) (C.evalGate u)
  let eval₀ : C.Gate → ℚ := fun u => MvPolynomial.aeval (permPairAssign σ₀ τ₀) (C.evalGate u)
  let AgMem : BipSymGroup n × Equiv.Perm C.Gate → Prop := fun q =>
    (∀ i ∈ suppL g, q.1.1 i = i) ∧
    (∀ j ∈ suppR g, q.1.2 j = j) ∧
    IsCircuitAuto C (bipSymMap q.1) q.2 ∧
    q.2 g = g
  let Ag : Finset (BipSymGroup n × Equiv.Perm C.Gate) := Finset.univ.filter AgMem
  have hAg_one : (1 : BipSymGroup n × Equiv.Perm C.Gate) ∈ Ag := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl, fun _ _ => rfl, ?_, rfl⟩
    change IsCircuitAuto C (bipSymMap 1) 1
    rw [bipSymMap_one]
    exact IsCircuitAuto.one C
  have hAg_mul : ∀ {q₁ q₂}, q₁ ∈ Ag → q₂ ∈ Ag → q₁ * q₂ ∈ Ag := by
    intro q₁ q₂ hq₁ hq₂
    rcases (Finset.mem_filter.mp hq₁).2 with ⟨hL₁, hR₁, hA₁, hf₁⟩
    rcases (Finset.mem_filter.mp hq₂).2 with ⟨hL₂, hR₂, hA₂, hf₂⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · intro i hi; change q₁.1.1 (q₂.1.1 i) = i; rw [hL₂ i hi, hL₁ i hi]
    · intro j hj; change q₁.1.2 (q₂.1.2 j) = j; rw [hR₂ j hj, hR₁ j hj]
    · change IsCircuitAuto C (bipSymMap (q₁.1 * q₂.1)) (q₁.2 * q₂.2)
      rw [bipSymMap_mul]
      exact hA₁.mul hA₂
    · change q₁.2 (q₂.2 g) = g; rw [hf₂, hf₁]
  have hAg_inv : ∀ {q}, q ∈ Ag → q⁻¹ ∈ Ag := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hL, hR, hA, hf⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact q.1.1.injective (by
        change (q.1.1 * q.1.1⁻¹) i = q.1.1 i; simp [hL i hi])
    · intro j hj; exact q.1.2.injective (by
        change (q.1.2 * q.1.2⁻¹) j = q.1.2 j; simp [hR j hj])
    · exact hA.inv_bipSymMap
    · exact q.2.injective (by change (q.2 * q.2⁻¹) g = q.2 g; simp [hf])
  have hAg_child : ∀ q ∈ Ag, ∀ u ∈ C.inChildren g, q.2 u ∈ C.inChildren g := by
    intro q hq u hu
    rcases (Finset.mem_filter.mp hq).2 with ⟨_, _, hA, hf⟩
    have hwire : (u, g) ∈ C.wires := (C.mem_inChildren u g).mp hu
    have hwire' : (q.2 u, q.2 g) ∈ C.wires := (hA.1 u g).mpr hwire
    rw [hf] at hwire'
    exact (C.mem_inChildren _ _).mpr hwire'
  -- Single-orbit multiplicity equality for any `u₀ ∈ C.inChildren g`.
  have horbit_count : ∀ u₀ ∈ C.inChildren g,
      let O := Ag.image (fun q => q.2 u₀)
      ∀ v : ℚ,
        (O.filter (fun u => eval₁ u = v)).card =
          (O.filter (fun u => eval₀ u = v)).card := by
    intro u₀ hu₀ O v
    let mStab : ℕ := (Ag.filter (fun q => q.2 u₀ = u₀)).card
    have hmStab_pos : 0 < mStab :=
      Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨hAg_one, rfl⟩⟩
    have hgate_fiber : ∀ u ∈ O, (Ag.filter (fun q => q.2 u₀ = u)).card = mStab := by
      intro u huO
      rcases Finset.mem_image.mp huO with ⟨qu, hquAg, rfl⟩
      refine Finset.card_bij (fun q _ => qu⁻¹ * q) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqAg, hqu₀⟩
        refine Finset.mem_filter.mpr ⟨hAg_mul (hAg_inv hquAg) hqAg, ?_⟩
        change qu.2⁻¹ (q.2 u₀) = u₀
        rw [hqu₀]
        change (qu.2⁻¹ * qu.2) u₀ = u₀
        simp
      · intro q₁ _ q₂ _ hEq
        have hm := congrArg (fun r => qu * r) hEq
        simpa [mul_assoc] using hm
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrAg, hru₀⟩
        refine ⟨qu * r, Finset.mem_filter.mpr ⟨hAg_mul hquAg hrAg, ?_⟩, ?_⟩
        · change qu.2 (r.2 u₀) = qu.2 u₀; rw [hru₀]
        · simp
    have hgate_maps : ∀ q ∈ Ag, q.2 u₀ ∈ O :=
      fun q hq => Finset.mem_image_of_mem _ hq
    have hcnt₁_gate := card_filter_uniform_fiber Ag O (fun q => q.2 u₀) mStab
      hgate_maps hgate_fiber (fun u => eval₁ u = v)
    have hcnt₀_gate := card_filter_uniform_fiber Ag O (fun q => q.2 u₀) mStab
      hgate_maps hgate_fiber (fun u => eval₀ u = v)
    -- Tuple projection `qtupAll : BipSymGroup n × Equiv.Perm C.Gate → Tup`.
    let UL := Finset.univ \ suppL g
    let UR := Finset.univ \ suppR g
    let NL := suppL u₀ \ suppL g
    let NR := suppR u₀ \ suppR g
    let a := NL.card
    let c := NR.card
    let eNL : Fin a ≃ {i : Fin n // i ∈ NL} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe NL)).symm
    let eNR : Fin c ≃ {j : Fin n // j ∈ NR} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe NR)).symm
    let baseL : InjTuple UL a :=
      ⟨fun t => (eNL t).1,
        ⟨fun t => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (eNL t).2).2⟩,
         fun t₁ t₂ h => eNL.injective (Subtype.ext h)⟩⟩
    let baseR : InjTuple UR c :=
      ⟨fun t => (eNR t).1,
        ⟨fun t => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (eNR t).2).2⟩,
         fun t₁ t₂ h => eNR.injective (Subtype.ext h)⟩⟩
    let Tup := InjTuple UL a × InjTuple UR c
    let qtup : {q // q ∈ Ag} → Tup := fun q =>
      have hq := (Finset.mem_filter.mp q.2).2
      (⟨fun t => q.1.1.1 (baseL.1 t),
        ⟨fun t => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
          (Finset.mem_sdiff.mp (baseL.2.1 t)).2
            (q.1.1.1.injective (hq.1 _ hmem) ▸ hmem)⟩,
         fun t₁ t₂ h => baseL.2.2 (q.1.1.1.injective h)⟩⟩,
       ⟨fun t => q.1.1.2 (baseR.1 t),
        ⟨fun t => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
          (Finset.mem_sdiff.mp (baseR.2.1 t)).2
            (q.1.1.2.injective (hq.2.1 _ hmem) ▸ hmem)⟩,
         fun t₁ t₂ h => baseR.2.2 (q.1.1.2.injective h)⟩⟩)
    let qtupAll : BipSymGroup n × Equiv.Perm C.Gate → Tup := fun q =>
      if hq : q ∈ Ag then qtup ⟨q, hq⟩ else (baseL, baseR)
    have hqtup_fst : ∀ (q : BipSymGroup n × Equiv.Perm C.Gate), q ∈ Ag →
        ∀ t : Fin a, (qtupAll q).1.1 t = q.1.1 (baseL.1 t) := by
      intro q hq t; simp [qtupAll, hq, qtup]
    have hqtup_snd : ∀ (q : BipSymGroup n × Equiv.Perm C.Gate), q ∈ Ag →
        ∀ t : Fin c, (qtupAll q).2.1 t = q.1.2 (baseR.1 t) := by
      intro q hq t; simp [qtupAll, hq, qtup]
    have ha_lt : a < p :=
      lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) (hsuppL_card u₀)
    have hc_lt : c < p :=
      lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) (hsuppR_card u₀)
    have hUL_card : a + 2 ≤ UL.card := by
      have h1 : UL.card = n - (suppL g).card := by
        dsimp only [UL]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
      have h2 := hsuppL_card g
      omega
    have hUR_card : c + 2 ≤ UR.card := by
      have h1 : UR.card = n - (suppR g).card := by
        dsimp only [UR]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
      have h2 := hsuppR_card g
      omega
    have htrans_tup : ∀ p_tup : Tup, ∃ qw ∈ Ag, qtupAll qw = p_tup := by
      rintro ⟨wL, wR⟩
      let PL : Equiv.Perm (Fin n) → Prop :=
        fun α => (∀ i ∈ suppL g, α i = i) ∧ (gateGroupL C hsym g).mem α
      let PR : Equiv.Perm (Fin n) → Prop :=
        fun β => (∀ j ∈ suppR g, β j = j) ∧ (gateGroupR C hsym g).mem β
      obtain ⟨αw, ⟨hα_fix, σL, hσL_auto, hσL_g⟩, _, hα_eq⟩ :=
        exists_perm_eq_on_injTuple (U := UL) (P := PL)
          ⟨fun _ _ => rfl, (gateGroupL C hsym g).one_mem⟩
          (fun {a1 a2} ⟨hf1, hm1⟩ ⟨hf2, hm2⟩ =>
            ⟨fun i hi => by change a1 (a2 i) = i; rw [hf2 i hi, hf1 i hi],
             (gateGroupL C hsym g).mul_mem hm1 hm2⟩)
          (fun {x y z} hx hy hz hxy hxz hyz =>
            ⟨fun i hi => threeCycle_apply_of_ne
              (fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hi))
              (fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hi))
              (fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hi)),
             hsuppL_3 g (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2
               (Finset.mem_sdiff.mp hz).2 hxy hxz hyz⟩)
          hUL_card baseL.1 wL.1 baseL.2.1 baseL.2.2 wL.2.1 wL.2.2
      obtain ⟨βw, ⟨hβ_fix, σR, hσR_auto, hσR_g⟩, _, hβ_eq⟩ :=
        exists_perm_eq_on_injTuple (U := UR) (P := PR)
          ⟨fun _ _ => rfl, (gateGroupR C hsym g).one_mem⟩
          (fun {b1 b2} ⟨hf1, hm1⟩ ⟨hf2, hm2⟩ =>
            ⟨fun j hj => by change b1 (b2 j) = j; rw [hf2 j hj, hf1 j hj],
             (gateGroupR C hsym g).mul_mem hm1 hm2⟩)
          (fun {x y z} hx hy hz hxy hxz hyz =>
            ⟨fun j hj => threeCycle_apply_of_ne
              (fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hj))
              (fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hj))
              (fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hj)),
             hsuppR_3 g (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2
               (Finset.mem_sdiff.mp hz).2 hxy hxz hyz⟩)
          hUR_card baseR.1 wR.1 baseR.2.1 baseR.2.2 wR.2.1 wR.2.2
      let qw : BipSymGroup n × Equiv.Perm C.Gate := ((αw, βw), σL * σR)
      have hqw_mem : qw ∈ Ag := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_fix, hβ_fix, ?_, ?_⟩
        · change IsCircuitAuto C (bipSymMap (αw, βw)) (σL * σR)
          have hpair : ((αw, βw) : BipSymGroup n) = (αw, 1) * (1, βw) := by
            ext <;> simp
          rw [hpair, bipSymMap_mul]
          exact hσL_auto.mul hσR_auto
        · change σL (σR g) = g; rw [hσR_g, hσL_g]
      refine ⟨qw, hqw_mem, Prod.ext ?_ ?_⟩
      · apply Subtype.ext; funext t; rw [hqtup_fst qw hqw_mem t]; exact hα_eq t
      · apply Subtype.ext; funext t; rw [hqtup_snd qw hqw_mem t]; exact hβ_eq t
    let mTup : ℕ := (Ag.filter (fun q => qtupAll q = (baseL, baseR))).card
    have hmTup_pos : 0 < mTup := by
      refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨hAg_one, ?_⟩⟩
      refine Prod.ext (Subtype.ext (funext fun t => ?_)) (Subtype.ext (funext fun t => ?_))
      · rw [hqtup_fst 1 hAg_one t]; rfl
      · rw [hqtup_snd 1 hAg_one t]; rfl
    have htup_fiber : ∀ p_tup : Tup,
        (Ag.filter (fun q => qtupAll q = p_tup)).card = mTup := by
      intro p_tup
      obtain ⟨qw, hqwAg, hqw_eq⟩ := htrans_tup p_tup
      have hqw1 : ∀ t, qw.1.1 (baseL.1 t) = p_tup.1.1 t := fun t => by
        rw [← hqtup_fst qw hqwAg t, hqw_eq]
      have hqw2 : ∀ t, qw.1.2 (baseR.1 t) = p_tup.2.1 t := fun t => by
        rw [← hqtup_snd qw hqwAg t, hqw_eq]
      refine Finset.card_bij (fun q _ => qw⁻¹ * q) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqAg, hqp⟩
        have hmulAg : qw⁻¹ * q ∈ Ag := hAg_mul (hAg_inv hqwAg) hqAg
        refine Finset.mem_filter.mpr ⟨hmulAg, Prod.ext ?_ ?_⟩
        · apply Subtype.ext; funext t
          rw [hqtup_fst (qw⁻¹ * q) hmulAg t]
          have hq1 : q.1.1 (baseL.1 t) = p_tup.1.1 t := by
            rw [← hqtup_fst q hqAg t, hqp]
          change qw.1.1⁻¹ (q.1.1 (baseL.1 t)) = baseL.1 t
          rw [hq1, ← hqw1 t]
          change (qw.1.1⁻¹ * qw.1.1) (baseL.1 t) = baseL.1 t; simp
        · apply Subtype.ext; funext t
          rw [hqtup_snd (qw⁻¹ * q) hmulAg t]
          have hq2 : q.1.2 (baseR.1 t) = p_tup.2.1 t := by
            rw [← hqtup_snd q hqAg t, hqp]
          change qw.1.2⁻¹ (q.1.2 (baseR.1 t)) = baseR.1 t
          rw [hq2, ← hqw2 t]
          change (qw.1.2⁻¹ * qw.1.2) (baseR.1 t) = baseR.1 t; simp
      · intro q₁ _ q₂ _ hEq
        have hm := congrArg (fun r => qw * r) hEq
        simpa [mul_assoc] using hm
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrAg, hrbase⟩
        have hmulAg : qw * r ∈ Ag := hAg_mul hqwAg hrAg
        refine ⟨qw * r, Finset.mem_filter.mpr ⟨hmulAg, Prod.ext ?_ ?_⟩, by simp⟩
        · apply Subtype.ext; funext t
          rw [hqtup_fst (qw * r) hmulAg t]
          have hr1 : r.1.1 (baseL.1 t) = baseL.1 t := by
            rw [← hqtup_fst r hrAg t, hrbase]
          change qw.1.1 (r.1.1 (baseL.1 t)) = p_tup.1.1 t
          rw [hr1, hqw1 t]
        · apply Subtype.ext; funext t
          rw [hqtup_snd (qw * r) hmulAg t]
          have hr2 : r.1.2 (baseR.1 t) = baseR.1 t := by
            rw [← hqtup_snd r hrAg t, hrbase]
          change qw.1.2 (r.1.2 (baseR.1 t)) = p_tup.2.1 t
          rw [hr2, hqw2 t]
    have hD_le : 2 ^ (a + c) * Dnext ≤ 2 ^ (2 * p) * Dnext :=
      Nat.mul_le_mul_right Dnext (Nat.pow_le_pow_right (by decide) (by omega))
    have hDn_tup : 2 ^ (a + c) * Dnext < n := lt_of_le_of_lt hD_le hExp_n
    obtain ⟨Ψ, hΨ⟩ := exists_bip_injTuple_equiv hΦ₁ hΦ₀ hDn_tup (hIso.mono hD_le)
    have hSL_sub : suppL u₀ ⊆ suppL g ∪ Finset.univ.image baseL.1 := by
      intro i hi
      by_cases hig : i ∈ suppL g
      · exact Finset.mem_union_left _ hig
      · have hiNL : i ∈ NL := Finset.mem_sdiff.mpr ⟨hi, hig⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨eNL.symm ⟨i, hiNL⟩,
          Finset.mem_univ _, ?_⟩)
        change (eNL (eNL.symm ⟨i, hiNL⟩)).1 = i
        rw [eNL.apply_symm_apply]
    have hSR_sub : suppR u₀ ⊆ suppR g ∪ Finset.univ.image baseR.1 := by
      intro j hj
      by_cases hjg : j ∈ suppR g
      · exact Finset.mem_union_left _ hjg
      · have hjNR : j ∈ NR := Finset.mem_sdiff.mpr ⟨hj, hjg⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨eNR.symm ⟨j, hjNR⟩,
          Finset.mem_univ _, ?_⟩)
        change (eNR (eNR.symm ⟨j, hjNR⟩)).1 = j
        rw [eNR.apply_symm_apply]
    have hcross_eq : ∀ (p_tup : Tup) (q₁ q₀ : BipSymGroup n × Equiv.Perm C.Gate),
        q₁ ∈ Ag → qtupAll q₁ = p_tup →
        q₀ ∈ Ag → qtupAll q₀ = Ψ p_tup →
        eval₁ (q₁.2 u₀) = eval₀ (q₀.2 u₀) := by
      intro p_tup q₁ q₀ hq₁Ag hq₁_tup hq₀Ag hq₀_tup
      rcases (Finset.mem_filter.mp hq₁Ag).2 with ⟨hL₁, hR₁, hA₁, _⟩
      rcases (Finset.mem_filter.mp hq₀Ag).2 with ⟨hL₀, hR₀, hA₀, _⟩
      have hb₁L : ∀ t, q₁.1.1 (baseL.1 t) = p_tup.1.1 t := fun t => by
        rw [← hqtup_fst q₁ hq₁Ag t, hq₁_tup]
      have hb₁R : ∀ t, q₁.1.2 (baseR.1 t) = p_tup.2.1 t := fun t => by
        rw [← hqtup_snd q₁ hq₁Ag t, hq₁_tup]
      have hb₀L : ∀ t, q₀.1.1 (baseL.1 t) = (Ψ p_tup).1.1 t := fun t => by
        rw [← hqtup_fst q₀ hq₀Ag t, hq₀_tup]
      have hb₀R : ∀ t, q₀.1.2 (baseR.1 t) = (Ψ p_tup).2.1 t := fun t => by
        rw [← hqtup_snd q₀ hq₀Ag t, hq₀_tup]
      have hIso_u₀ := hΨ p_tup baseL.1 baseR.1 hSL_sub hSR_sub q₁.1 q₀.1
        hL₁ hR₁ hL₀ hR₀ hb₁L hb₁R hb₀L hb₀R
      have hGood₁' : GoodBipPerm n
          (stepPerm (q₁.1.2⁻¹ * σ₁ * q₁.1.1) (q₁.1.1⁻¹ * τ₁ * q₁.1.2)) := by
        rw [stepPerm_conj]
        exact hΦ₁.conj_bipVertexPerm q₁.1
      have hGood₀' : GoodBipPerm n
          (stepPerm (q₀.1.2⁻¹ * σ₀ * q₀.1.1) (q₀.1.1⁻¹ * τ₀ * q₀.1.2)) := by
        rw [stepPerm_conj]
        exact hΦ₀.conj_bipVertexPerm q₀.1
      have hih_eq := hchild_ih u₀ hu₀ hGood₁' hGood₀' hIso_u₀
      dsimp only [eval₁, eval₀]
      rw [evalGate_of_isCircuitAuto hA₁ u₀, evalGate_of_isCircuitAuto hA₀ u₀,
          MvPolynomial.aeval_rename, MvPolynomial.aeval_rename,
          permPairAssign_comp_bipSymMap, permPairAssign_comp_bipSymMap]
      exact hih_eq
    have hAg_count_eq :
        (Ag.filter (fun q => eval₁ (q.2 u₀) = v)).card =
          (Ag.filter (fun q => eval₀ (q.2 u₀) = v)).card := by
      have hpart₁ :
          (Ag.filter (fun q => eval₁ (q.2 u₀) = v)).card =
            ∑ p_tup : Tup,
              ((Ag.filter (fun q => qtupAll q = p_tup)).filter
                (fun q => eval₁ (q.2 u₀) = v)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := qtupAll)
          (t := (Finset.univ : Finset Tup)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun p_tup _ => ?_
        congr 1; ext q
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hq1, hq2⟩, hq3⟩ => ⟨⟨hq1, hq3⟩, hq2⟩,
               fun ⟨⟨hq1, hq3⟩, hq2⟩ => ⟨⟨hq1, hq2⟩, hq3⟩⟩
      have hpart₀ :
          (Ag.filter (fun q => eval₀ (q.2 u₀) = v)).card =
            ∑ p_tup' : Tup,
              ((Ag.filter (fun q => qtupAll q = p_tup')).filter
                (fun q => eval₀ (q.2 u₀) = v)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := qtupAll)
          (t := (Finset.univ : Finset Tup)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun p_tup' _ => ?_
        congr 1; ext q
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hq1, hq2⟩, hq3⟩ => ⟨⟨hq1, hq3⟩, hq2⟩,
               fun ⟨⟨hq1, hq3⟩, hq2⟩ => ⟨⟨hq1, hq2⟩, hq3⟩⟩
      have hpart₀' :
          (Ag.filter (fun q => eval₀ (q.2 u₀) = v)).card =
            ∑ p_tup : Tup,
              ((Ag.filter (fun q => qtupAll q = Ψ p_tup)).filter
                (fun q => eval₀ (q.2 u₀) = v)).card := by
        rw [hpart₀, ← Equiv.sum_comp Ψ]
      rw [hpart₁, hpart₀']
      refine Finset.sum_congr rfl fun p_tup _ => ?_
      let F₁ := Ag.filter (fun q => qtupAll q = p_tup)
      let F₀ := Ag.filter (fun q => qtupAll q = Ψ p_tup)
      have hF₁_card : F₁.card = mTup := htup_fiber p_tup
      have hF₀_card : F₀.card = mTup := htup_fiber (Ψ p_tup)
      obtain ⟨q₀_wit, hq₀_wit⟩ := Finset.card_pos.mp (by rw [hF₀_card]; exact hmTup_pos)
      obtain ⟨q₁_wit, hq₁_wit⟩ := Finset.card_pos.mp (by rw [hF₁_card]; exact hmTup_pos)
      have hconst₁ : ∀ q₁ ∈ F₁, eval₁ (q₁.2 u₀) = eval₀ (q₀_wit.2 u₀) := fun q₁ hq₁ =>
        hcross_eq p_tup q₁ q₀_wit
          (Finset.mem_filter.mp hq₁).1 (Finset.mem_filter.mp hq₁).2
          (Finset.mem_filter.mp hq₀_wit).1 (Finset.mem_filter.mp hq₀_wit).2
      have hconst₀ : ∀ q₀ ∈ F₀, eval₀ (q₀.2 u₀) = eval₀ (q₀_wit.2 u₀) := fun q₀ hq₀ => by
        rw [← hcross_eq p_tup q₁_wit q₀
          (Finset.mem_filter.mp hq₁_wit).1 (Finset.mem_filter.mp hq₁_wit).2
          (Finset.mem_filter.mp hq₀).1 (Finset.mem_filter.mp hq₀).2]
        exact hconst₁ q₁_wit hq₁_wit
      by_cases hv_eq : eval₀ (q₀_wit.2 u₀) = v
      · have heq₁ : F₁.filter (fun q => eval₁ (q.2 u₀) = v) = F₁ :=
          Finset.filter_true_of_mem fun q hq => (hconst₁ q hq).trans hv_eq
        have heq₀ : F₀.filter (fun q => eval₀ (q.2 u₀) = v) = F₀ :=
          Finset.filter_true_of_mem fun q hq => (hconst₀ q hq).trans hv_eq
        change (F₁.filter _).card = (F₀.filter _).card
        rw [heq₁, heq₀, hF₁_card, hF₀_card]
      · have heq₁ : F₁.filter (fun q => eval₁ (q.2 u₀) = v) = ∅ :=
          Finset.filter_false_of_mem fun q hq h => hv_eq ((hconst₁ q hq).symm.trans h)
        have heq₀ : F₀.filter (fun q => eval₀ (q.2 u₀) = v) = ∅ :=
          Finset.filter_false_of_mem fun q hq h => hv_eq ((hconst₀ q hq).symm.trans h)
        change (F₁.filter _).card = (F₀.filter _).card
        rw [heq₁, heq₀]
    rw [hcnt₁_gate, hcnt₀_gate] at hAg_count_eq
    exact Nat.eq_of_mul_eq_mul_left hmStab_pos hAg_count_eq
  -- Aggregate across all `Ag`-orbits in `C.inChildren g` by strong induction on `W.card`.
  have hagg : ∀ (k : ℕ) (W : Finset C.Gate),
      W.card = k →
      W ⊆ C.inChildren g →
      (∀ q ∈ Ag, ∀ u ∈ W, q.2 u ∈ W) →
      (∑ u ∈ W, eval₁ u) = (∑ u ∈ W, eval₀ u) ∧
      (∏ u ∈ W, eval₁ u) = (∏ u ∈ W, eval₀ u) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ihW =>
        intro W hWcard hWsub hWinv
        by_cases hWemp : W = ∅
        · subst hWemp; simp
        · obtain ⟨u₀, hu₀W⟩ := Finset.nonempty_iff_ne_empty.mpr hWemp
          let O := Ag.image (fun q => q.2 u₀)
          have hu₀O : u₀ ∈ O := Finset.mem_image.mpr ⟨1, hAg_one, rfl⟩
          have hOW : O ⊆ W := by
            intro u huO
            rcases Finset.mem_image.mp huO with ⟨q, hqAg, rfl⟩
            exact hWinv q hqAg u₀ hu₀W
          obtain ⟨hO_sum, hO_prod⟩ :=
            sum_and_prod_eq_of_count_eq eval₁ eval₀ O O rfl
              (horbit_count u₀ (hWsub hu₀W))
          let W' := W \ O
          have hW'_card : W'.card < k := by
            have hpos : 0 < O.card := Finset.card_pos.mpr ⟨u₀, hu₀O⟩
            have hsum := Finset.card_sdiff_add_card_eq_card hOW
            dsimp only [W']
            omega
          have hW'_sub : W' ⊆ C.inChildren g := Finset.Subset.trans Finset.sdiff_subset hWsub
          have hW'_inv : ∀ q ∈ Ag, ∀ u ∈ W', q.2 u ∈ W' := by
            intro q hqAg u huW'
            rcases Finset.mem_sdiff.mp huW' with ⟨huW, huNotO⟩
            refine Finset.mem_sdiff.mpr ⟨hWinv q hqAg u huW, fun hmemO => ?_⟩
            rcases Finset.mem_image.mp hmemO with ⟨r, hrAg, hrEq⟩
            have huEq : u = (q⁻¹ * r).2 u₀ := by
              change u = q.2⁻¹ (r.2 u₀)
              rw [hrEq]
              change u = (q.2⁻¹ * q.2) u; simp
            exact huNotO (huEq ▸ Finset.mem_image_of_mem _
              (hAg_mul (hAg_inv hqAg) hrAg))
          obtain ⟨hW'_sum, hW'_prod⟩ := ihW W'.card hW'_card W' rfl hW'_sub hW'_inv
          constructor
          · rw [← Finset.sum_sdiff hOW, ← Finset.sum_sdiff hOW, hO_sum, hW'_sum]
          · rw [← Finset.prod_sdiff hOW, ← Finset.prod_sdiff hOW, hO_prod, hW'_prod]
  exact hagg (C.inChildren g).card (C.inChildren g) rfl ( Finset.Subset.refl _) hAg_child

/-- **Quantitative bounded-depth `(Sym_n × Sym_n)`-symmetric `IPS_LIN'` size lower bound:**
Every `(Sym_n × Sym_n)`-symmetric `IPS_LIN'` refutation `C` of `bijTraceAxiom r` over `ℚ` of
depth `≤ Δ` has gate size at least `min (k₀!) (m^p)`. -/
theorem bijTrace_bounded_depth_sym_projected_lower_bound_proof
    {r Δ p k₀ m : ℕ}
    (hp : 1 ≤ p) (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m)
    (hBochert : 4 * k₀ ≤ dimN r)
    (hBoot : 4 * k₀ * (p * m + 2) ≤ dimN r)
    (hBall : 16 * p * 3 ^ (2 * p * Δ + 1) ≤ dimN r)
    (C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ)
    (hC : IsSymProjectedPrimaryRefutation (bijTraceAxiom r) .trace
      (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C)
    (hdepth : circuitDepth C ≤ Δ) :
    min (Nat.factorial k₀) (m ^ p) ≤ C.size := by
  classical
  by_contra hlt_not
  have hs : C.size < min (Nat.factorial k₀) (m ^ p) := Nat.lt_of_not_le hlt_not
  obtain ⟨hExpMax, h4p⟩ := pow_two_lt_dimN_of_hBall hp hBall
  have hsym : ∀ π : BipSymGroup (dimN r), C.ExtendsToAutomorphism (bipSymMap π) := hC.symmetric
  let HasAll3 (H : BoundedIndexPermGroup (dimN r) C.size) : Prop :=
    ∀ x y z : Fin (dimN r), x ≠ y → x ≠ z → y ≠ z → H.mem (threeCycle x y z)
  let suppL : C.Gate → Finset (Fin (dimN r)) := fun g =>
    if HasAll3 (gateGroupL C hsym g) then ∅
    else Classical.choose
      ((gateGroupL C hsym g).exists_support_lt_of_bounded_index hp hk₀ hm hBochert hBoot hs)
  let suppR : C.Gate → Finset (Fin (dimN r)) := fun g =>
    if HasAll3 (gateGroupR C hsym g) then ∅
    else Classical.choose
      ((gateGroupR C hsym g).exists_support_lt_of_bounded_index hp hk₀ hm hBochert hBoot hs)
  have hsuppL_card : ∀ g : C.Gate, (suppL g).card < p := by
    intro g; dsimp only [suppL]; split_ifs
    · simp; omega
    · exact (Classical.choose_spec
        ((gateGroupL C hsym g).exists_support_lt_of_bounded_index
          hp hk₀ hm hBochert hBoot hs)).1
  have hsuppR_card : ∀ g : C.Gate, (suppR g).card < p := by
    intro g; dsimp only [suppR]; split_ifs
    · simp; omega
    · exact (Classical.choose_spec
        ((gateGroupR C hsym g).exists_support_lt_of_bounded_index
          hp hk₀ hm hBochert hBoot hs)).1
  have hsuppL_3 : ∀ (g : C.Gate) {x y z : Fin (dimN r)},
      x ∉ suppL g → y ∉ suppL g → z ∉ suppL g →
      x ≠ y → x ≠ z → y ≠ z → (gateGroupL C hsym g).mem (threeCycle x y z) := by
    intro g x y z hx hy hz hxy hxz hyz
    dsimp only [suppL] at hx hy hz
    by_cases h : HasAll3 (gateGroupL C hsym g)
    · exact h x y z hxy hxz hyz
    · simp only [h, ↓reduceIte] at hx hy hz
      exact (Classical.choose_spec
        ((gateGroupL C hsym g).exists_support_lt_of_bounded_index
          hp hk₀ hm hBochert hBoot hs)).2 hx hy hz hxy hxz hyz
  have hsuppR_3 : ∀ (g : C.Gate) {x y z : Fin (dimN r)},
      x ∉ suppR g → y ∉ suppR g → z ∉ suppR g →
      x ≠ y → x ≠ z → y ≠ z → (gateGroupR C hsym g).mem (threeCycle x y z) := by
    intro g x y z hx hy hz hxy hxz hyz
    dsimp only [suppR] at hx hy hz
    by_cases h : HasAll3 (gateGroupR C hsym g)
    · exact h x y z hxy hxz hyz
    · simp only [h, ↓reduceIte] at hx hy hz
      exact (Classical.choose_spec
        ((gateGroupR C hsym g).exists_support_lt_of_bounded_index
          hp hk₀ hm hBochert hBoot hs)).2 hx hy hz hxy hxz hyz
  have hsuppL_out : suppL C.output = ∅ := by
    have hall : HasAll3 (gateGroupL C hsym C.output) := by
      intro x y z _ _ _
      obtain ⟨σ, hσ⟩ := hsym (threeCycle x y z, 1)
      exact ⟨σ, hσ, IsCircuitAuto.fix_output hσ⟩
    simp [suppL, hall]
  have hsuppR_out : suppR C.output = ∅ := by
    have hall : HasAll3 (gateGroupR C hsym C.output) := by
      intro x y z _ _ _
      obtain ⟨σ, hσ⟩ := hsym (1, threeCycle x y z)
      exact ⟨σ, hσ, IsCircuitAuto.fix_output hσ⟩
    simp [suppR, hall]
  have hinput_supp : ∀ (g : C.Gate) (b : Bool) (a c : Fin (dimN r)),
      C.label g = .var (Sum.inl (b, a, c)) →
      (if b = false then a ∈ suppL g ∧ c ∈ suppR g else a ∈ suppR g ∧ c ∈ suppL g) := by
    intro g b a c hlab
    have hnot_outL : ∀ idx : Fin (dimN r),
        (∀ α : Equiv.Perm (Fin (dimN r)), (gateGroupL C hsym g).mem α → α idx = idx) →
        idx ∈ suppL g := by
      intro idx hfix_idx
      by_contra hnot
      let rem := (Finset.univ \ suppL g).erase idx
      have hrem_card : 2 ≤ rem.card := by
        have h1 : (Finset.univ \ suppL g).card = dimN r - (suppL g).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
        have hmem_sdiff : idx ∈ Finset.univ \ suppL g :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, hnot⟩
        have h2 : rem.card = (Finset.univ \ suppL g).card - 1 :=
          Finset.card_erase_of_mem hmem_sdiff
        have hsc := hsuppL_card g
        omega
      obtain ⟨y, hy_rem⟩ := Finset.card_pos.mp (by omega : 0 < rem.card)
      obtain ⟨z, hz_era⟩ := Finset.card_pos.mp (by
        have := Finset.card_erase_of_mem hy_rem; omega : 0 < (rem.erase y).card)
      have hz_rem : z ∈ rem := Finset.mem_of_mem_erase hz_era
      have hzy : z ≠ y := (Finset.mem_erase.mp hz_era).1
      have hy_ne : y ≠ idx := (Finset.mem_erase.mp hy_rem).1
      have hz_ne : z ≠ idx := (Finset.mem_erase.mp hz_rem).1
      have hy_not : y ∉ suppL g := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hy_rem)).2
      have hz_not : z ∉ suppL g := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz_rem)).2
      have hmem3 := hsuppL_3 g hnot hy_not hz_not (Ne.symm hy_ne) (Ne.symm hz_ne) (Ne.symm hzy)
      have hfx := hfix_idx (threeCycle idx y z) hmem3
      rw [threeCycle_apply_first (Ne.symm hy_ne) (Ne.symm hz_ne)] at hfx
      exact hy_ne hfx
    have hnot_outR : ∀ idx : Fin (dimN r),
        (∀ β : Equiv.Perm (Fin (dimN r)), (gateGroupR C hsym g).mem β → β idx = idx) →
        idx ∈ suppR g := by
      intro idx hfix_idx
      by_contra hnot
      let rem := (Finset.univ \ suppR g).erase idx
      have hrem_card : 2 ≤ rem.card := by
        have h1 : (Finset.univ \ suppR g).card = dimN r - (suppR g).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
        have hmem_sdiff : idx ∈ Finset.univ \ suppR g :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, hnot⟩
        have h2 : rem.card = (Finset.univ \ suppR g).card - 1 :=
          Finset.card_erase_of_mem hmem_sdiff
        have hsc := hsuppR_card g
        omega
      obtain ⟨y, hy_rem⟩ := Finset.card_pos.mp (by omega : 0 < rem.card)
      obtain ⟨z, hz_era⟩ := Finset.card_pos.mp (by
        have := Finset.card_erase_of_mem hy_rem; omega : 0 < (rem.erase y).card)
      have hz_rem : z ∈ rem := Finset.mem_of_mem_erase hz_era
      have hzy : z ≠ y := (Finset.mem_erase.mp hz_era).1
      have hy_ne : y ≠ idx := (Finset.mem_erase.mp hy_rem).1
      have hz_ne : z ≠ idx := (Finset.mem_erase.mp hz_rem).1
      have hy_not : y ∉ suppR g := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hy_rem)).2
      have hz_not : z ∉ suppR g := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz_rem)).2
      have hmem3 := hsuppR_3 g hnot hy_not hz_not (Ne.symm hy_ne) (Ne.symm hz_ne) (Ne.symm hzy)
      have hfx := hfix_idx (threeCycle idx y z) hmem3
      rw [threeCycle_apply_first (Ne.symm hy_ne) (Ne.symm hz_ne)] at hfx
      exact hy_ne hfx
    cases b
    · simp only [↓reduceIte]
      refine ⟨hnot_outL a fun α hmem => ?_, hnot_outR c fun β hmem => ?_⟩
      · rcases hmem with ⟨σ, hσ, hfg⟩
        have hl := hσ.2 g
        rw [hfg, hlab] at hl
        simp only [GateLabel.mapVar, bipSymMap, Sum.map_inl, bipActVar,
          GateLabel.var.injEq, Sum.inl.injEq, Prod.mk.injEq] at hl
        exact hl.2.1.symm
      · rcases hmem with ⟨σ, hσ, hfg⟩
        have hl := hσ.2 g
        rw [hfg, hlab] at hl
        simp only [GateLabel.mapVar, bipSymMap, Sum.map_inl, bipActVar,
          GateLabel.var.injEq, Sum.inl.injEq, Prod.mk.injEq] at hl
        exact hl.2.2.symm
    · simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨hnot_outR a fun β hmem => ?_, hnot_outL c fun α hmem => ?_⟩
      · rcases hmem with ⟨σ, hσ, hfg⟩
        have hl := hσ.2 g
        rw [hfg, hlab] at hl
        simp only [GateLabel.mapVar, bipSymMap, Sum.map_inl, bipActVar,
          GateLabel.var.injEq, Sum.inl.injEq, Prod.mk.injEq] at hl
        exact hl.2.1.symm
      · rcases hmem with ⟨σ, hσ, hfg⟩
        have hl := hσ.2 g
        rw [hfg, hlab] at hl
        simp only [GateLabel.mapVar, bipSymMap, Sum.map_inl, bipActVar,
          GateLabel.var.injEq, Sum.inl.injEq, Prod.mk.injEq] at hl
        exact hl.2.2.symm
  have heval_input : ∀ (g : C.Gate) {D : ℕ}, 1 ≤ D →
      (C.label g).isInput = true →
      ∀ {σ₁ τ₁ σ₀ τ₀ : Equiv.Perm (Fin (dimN r))},
        LocalIsoOnSet (stepPerm σ₁ τ₁) (stepPerm σ₀ τ₀) D
          (bipSet (suppL g) (suppR g)) id →
        MvPolynomial.aeval (permPairAssign σ₁ τ₁) (C.evalGate g) =
          MvPolynomial.aeval (permPairAssign σ₀ τ₀) (C.evalGate g) := by
    intro g D hD1 hisIn σ₁ τ₁ σ₀ τ₀ hIso
    rw [C.evalGate_eq g]
    cases hlab : C.label g with
    | add => rw [hlab] at hisIn; exact Bool.noConfusion hisIn
    | mul => rw [hlab] at hisIn; exact Bool.noConfusion hisIn
    | const c => simp
    | var z =>
        simp only [MvPolynomial.aeval_X]
        rcases z with ⟨b, a, c⟩ | y
        · have hmem := hinput_supp g b a c hlab
          cases b
          · simp only [↓reduceIte] at hmem
            have ha : (false, a) ∈ bipSet (suppL g) (suppR g) := mem_bipSet_false.mpr hmem.1
            have hc : (true, c) ∈ bipSet (suppL g) (suppR g) := mem_bipSet_true.mpr hmem.2
            have h1 := hIso.2 (false, a) ha (true, c) hc 1 (by simpa using hD1)
            simp only [zpow_one, id] at h1
            have hiff : σ₁ a = c ↔ σ₀ a = c := by
              constructor
              · intro h; exact (Prod.mk.inj (h1.mp (Prod.ext rfl h))).2
              · intro h; exact (Prod.mk.inj (h1.mpr (Prod.ext rfl h))).2
            simp only [permPairAssign, xAssign, hiff]
          · simp only [Bool.true_eq_false, ↓reduceIte] at hmem
            have ha : (true, a) ∈ bipSet (suppL g) (suppR g) := mem_bipSet_true.mpr hmem.1
            have hc : (false, c) ∈ bipSet (suppL g) (suppR g) := mem_bipSet_false.mpr hmem.2
            have h1 := hIso.2 (true, a) ha (false, c) hc 1 (by simpa using hD1)
            simp only [zpow_one, id] at h1
            have hiff : τ₁ a = c ↔ τ₀ a = c := by
              constructor
              · intro h; exact (Prod.mk.inj (h1.mp (Prod.ext rfl h))).2
              · intro h; exact (Prod.mk.inj (h1.mpr (Prod.ext rfl h))).2
            simp only [permPairAssign, xAssign, hiff]
        · cases y <;> rfl
  have hInd : ∀ (d : ℕ), d ≤ Δ →
      ∀ (g : C.Gate), gateDepth C g ≤ d →
      ∀ {σ₁ τ₁ σ₀ τ₀ : Equiv.Perm (Fin (dimN r))},
        GoodBipPerm (dimN r) (stepPerm σ₁ τ₁) →
        GoodBipPerm (dimN r) (stepPerm σ₀ τ₀) →
        LocalIsoOnSet (stepPerm σ₁ τ₁) (stepPerm σ₀ τ₀) (2 ^ (2 * p * d + 1))
          (bipSet (suppL g) (suppR g)) id →
        MvPolynomial.aeval (permPairAssign σ₁ τ₁) (C.evalGate g) =
          MvPolynomial.aeval (permPairAssign σ₀ τ₀) (C.evalGate g) := by
    intro d
    induction d with
    | zero =>
        intro _ g hgd σ₁ τ₁ σ₀ τ₀ _ _ hIso
        have hno_wire : ∀ u : C.Gate, (u, g) ∉ C.wires := fun u hu => by
          have := gateDepth_lt_of_wire C hu; omega
        exact heval_input g (Nat.one_le_pow _ 2 (by decide))
          ((C.label_iff_inDeg g).mp hno_wire) hIso
    | succ d ih =>
        intro hdΔ g hgd σ₁ τ₁ σ₀ τ₀ hΦ₁ hΦ₀ hIso
        by_cases hisIn : (C.label g).isInput = true
        · exact heval_input g (Nat.one_le_pow _ 2 (by decide)) hisIn hIso
        · have hexp_eq : 2 ^ (2 * p * (d + 1) + 1) = 2 ^ (2 * p) * 2 ^ (2 * p * d + 1) := by
            rw [← pow_add, Nat.mul_succ]
            congr 1
            omega
          have hExp_n : 2 ^ (2 * p) * 2 ^ (2 * p * d + 1) < dimN r := by
            rw [← hexp_eq]
            have hle : 2 * p * (d + 1) + 1 ≤ 2 * p * Δ + 1 := by
              have := Nat.mul_le_mul_left (2 * p) hdΔ; omega
            exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hle) hExpMax
          obtain ⟨hsum_all, hprod_all⟩ :=
            inChildren_sum_and_prod_eq h4p C hsym suppL suppR
              hsuppL_card hsuppR_card hsuppL_3 hsuppR_3 g hExp_n hΦ₁ hΦ₀ (hexp_eq ▸ hIso)
              (fun u hu {_ _ _ _} h1 h0 hi =>
                ih (le_of_lt (Nat.lt_of_succ_le hdΔ)) u
                  (by have := gateDepth_lt_of_wire C ((C.mem_inChildren u g).mp hu); omega)
                  h1 h0 hi)
          rw [C.evalGate_eq g]
          cases hlab : C.label g with
          | var _ => rw [hlab] at hisIn; simp [GateLabel.isInput] at hisIn
          | const _ => rw [hlab] at hisIn; simp [GateLabel.isInput] at hisIn
          | add =>
              rw [Finset.sum_attach (C.inChildren g) C.evalGate, map_sum, map_sum]
              exact hsum_all
          | mul =>
              rw [Finset.prod_attach (C.inChildren g) C.evalGate, map_prod, map_prod]
              exact hprod_all
  have hIso_out :
      LocalIsoOnSet
        (stepPerm (1 : Equiv.Perm (Fin (dimN r))) (singleCyclePerm r))
        (stepPerm (1 : Equiv.Perm (Fin (dimN r))) (twoCyclePerm r))
        (2 ^ (2 * p * Δ + 1))
        (bipSet (suppL C.output) (suppR C.output)) id := by
    rw [hsuppL_out, hsuppR_out]
    have hemp : bipSet (∅ : Finset (Fin (dimN r))) ∅ = ∅ := by simp [bipSet]
    rw [hemp]
    exact ⟨fun _ hx => absurd hx (Finset.notMem_empty _),
           fun _ hx => absurd hx (Finset.notMem_empty _)⟩
  have hout_eq :
      MvPolynomial.aeval (permPairAssign 1 (singleCyclePerm r)) C.eval =
        MvPolynomial.aeval (permPairAssign 1 (twoCyclePerm r)) C.eval :=
    hInd Δ (le_refl Δ) C.output hdepth
      (goodBipPerm_singleCycle r) (goodBipPerm_twoCycle r) hIso_out
  have h1 := trace_mul_aeval_permPairAssign_eq_one hC.certificate hC.projectedLinear
    1 (singleCyclePerm r)
  have h0 := trace_mul_aeval_permPairAssign_eq_one hC.certificate hC.projectedLinear
    1 (twoCyclePerm r)
  rw [aeval_trace_singleCyclePerm r, one_mul] at h1
  rw [aeval_trace_twoCyclePerm r, ← hout_eq, h1, mul_one] at h0
  have hn_pos : (0 : ℚ) < (dimN r : ℚ) := by
    exact_mod_cast (Nat.pow_pos (n := r + 1) (by decide : 0 < 2))
  have hn_zero : (dimN r : ℚ) = 0 :=
    add_right_cancel (h0.trans (zero_add (1 : ℚ)).symm)
  exact (ne_of_gt hn_pos) hn_zero

end TruthMines.BoundedDepthSymmetricIPS
