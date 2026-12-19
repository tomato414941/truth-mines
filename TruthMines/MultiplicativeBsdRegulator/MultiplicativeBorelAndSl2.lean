module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-!
# Multiplicative Borel–`SL₂` Dichotomy, Perfectness, and Vélu Exponential Cutoff

For an elliptic curve `E / ℚ` with multiplicative reduction `v_p(j(E)) = -n_p < 0`, local Tate
uniformization `E_{q_E}` (`PadicTateCurve`, `TateUniformizationAndTorsion`) equips the mod-`ℓ`
Galois image (`ℓ ∤ 6 p n_p Δ`) with the upper unipotent transvection group `U_ℓ⁺` fixing the
unique local Tate `μ_ℓ`-line `L_{1, ℓ} ⊂ E[ℓ]`. This module proves the Borel–`SL₂` / `GL₂`
dichotomy, `SL(2, ZMod ℓ)` perfectness (`ℓ ≥ 5`), and the exponential-vs-polynomial Vélu cutoff.
-/

@[expose] public noncomputable section

namespace TruthMines.MultiplicativeBsdRegulator

open Matrix Filter
open scoped MatrixGroups BigOperators

/-! ## Section 1: Elementary Borel–`SL₂` / `GL₂` Dichotomy and Abelian-Quotient Rigidity -/

section Sl2BorelDichotomy

/-- Upper unipotent transvection `u⁺(b) = !![1, b; 0, 1] ∈ SL(2, R)`. -/
def upperTransvection {R : Type*} [CommRing R] (b : R) : SL(2, R) :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Lower unipotent transvection `u⁻(s) = !![1, 0; s, 1] ∈ SL(2, R)`. -/
def lowerTransvection {R : Type*} [CommRing R] (s : R) : SL(2, R) :=
  ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Diagonal torus element `d(a) = !![a, 0; 0, a⁻¹] ∈ SL(2, F)` for `a : Fˣ`. -/
def sl2Diag {F : Type*} [Field F] (a : Fˣ) : SL(2, F) :=
  ⟨!![(a : F), 0; 0, ((a⁻¹ : Fˣ) : F)], by
    simp [Matrix.det_fin_two_of]⟩

@[simp] theorem upperTransvection_zero {R : Type*} [CommRing R] :
    upperTransvection (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperTransvection]

theorem upperTransvection_add {R : Type*} [CommRing R] (a b : R) :
    upperTransvection (a + b) = upperTransvection a * upperTransvection b := by
  ext i j
  change (upperTransvection (a + b) : Matrix (Fin 2) (Fin 2) R) i j =
    ((upperTransvection a : Matrix (Fin 2) (Fin 2) R) *
      (upperTransvection b : Matrix (Fin 2) (Fin 2) R)) i j
  fin_cases i <;> fin_cases j <;> simp [upperTransvection, add_comm]

theorem upperTransvection_pow_nat {R : Type*} [CommRing R] (b : R) (n : ℕ) :
    upperTransvection b ^ n = upperTransvection ((n : R) * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, upperTransvection_add]

theorem upperTransvection_mem_of_one_mem_zmod {ℓ : ℕ} [NeZero ℓ]
    (H : Subgroup SL(2, ZMod ℓ)) (h1 : upperTransvection (1 : ZMod ℓ) ∈ H)
    (b : ZMod ℓ) : upperTransvection b ∈ H := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod ℓ) = b := ⟨b.val, ZMod.natCast_zmod_val b⟩
  have hpow : upperTransvection (1 : ZMod ℓ) ^ n ∈ H := pow_mem h1 n
  simpa only [upperTransvection_pow_nat, mul_one] using hpow

theorem eq_upper_or_lowerTransvection_of_fin2 {R : Type*} [CommRing R]
    (i j : Fin 2) (hij : i ≠ j) (c : R) :
    SpecialLinearGroup.transvection hij c = upperTransvection c ∨
      SpecialLinearGroup.transvection hij c = lowerTransvection c := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · left
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single, upperTransvection]
  · right
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single, lowerTransvection]
  · exact (hij rfl).elim

/-- **Elementary Borel–`SL₂` Dichotomy Theorem**:
Over any field `F`, a subgroup `H ≤ SL(2, F)` containing all upper transvections `!![1, b; 0, 1]`
either fixes the line `F · e₀` (`∀ g ∈ H, g 1 0 = 0`) or equals all of `SL(2, F)`. -/
theorem sl2_eq_top_of_upperTransvections_and_not_fixing_e0 {F : Type*} [Field F]
    (H : Subgroup SL(2, F)) (hU : ∀ b : F, upperTransvection b ∈ H)
    (hmove : ∃ g ∈ H, (g : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    H = ⊤ := by
  obtain ⟨g, hgH, hc⟩ := hmove
  set a : F := (g : Matrix (Fin 2) (Fin 2) F) 0 0
  set b : F := (g : Matrix (Fin 2) (Fin 2) F) 0 1
  set c : F := (g : Matrix (Fin 2) (Fin 2) F) 1 0
  set d : F := (g : Matrix (Fin 2) (Fin 2) F) 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := g.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  -- Row-col elimination puts the Weyl element w = !![0, -c⁻¹; c, 0] inside H.
  let w : SL(2, F) := upperTransvection (-a * c⁻¹) * g * upperTransvection (-d * c⁻¹)
  have hwH : w ∈ H := mul_mem (mul_mem (hU _) hgH) (hU _)
  have hw_mat : (w : Matrix (Fin 2) (Fin 2) F) = !![0, -c⁻¹; c, 0] := by
    have hbc : b - a * c⁻¹ * d = -c⁻¹ := by
      field_simp [hc]
      linear_combination -hdet
    change (upperTransvection (-a * c⁻¹) : Matrix (Fin 2) (Fin 2) F) *
      (g : Matrix (Fin 2) (Fin 2) F) *
      (upperTransvection (-d * c⁻¹) : Matrix (Fin 2) (Fin 2) F) = !![0, -c⁻¹; c, 0]
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, upperTransvection, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change ((1 : F) * a + (-a * c⁻¹) * c) * 1 + ((1 : F) * b + (-a * c⁻¹) * d) * 0 = 0
      field_simp [hc]; try ring
    · change ((1 : F) * a + (-a * c⁻¹) * c) * (-d * c⁻¹) + ((1 : F) * b + (-a * c⁻¹) * d) * 1 =
          -c⁻¹
      have h00 : (1 : F) * a + (-a * c⁻¹) * c = 0 := by field_simp [hc]; try ring
      rw [h00, zero_mul, zero_add, mul_one, one_mul]
      linear_combination hbc
    · change ((0 : F) * a + 1 * c) * 1 + ((0 : F) * b + 1 * d) * 0 = c
      ring
    · change ((0 : F) * a + 1 * c) * (-d * c⁻¹) + ((0 : F) * b + 1 * d) * 1 = 0
      field_simp [hc]; try ring
  have hw_inv_mat : ((w⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = !![0, c⁻¹; -c, 0] := by
    rw [SpecialLinearGroup.coe_inv, hw_mat, Matrix.adjugate_fin_two]
    rw [← Matrix.ext_iff]
    simp
  -- Conjugating upperTransvection (-s * (c ^ 2)⁻¹) by w produces every lowerTransvection s!
  have hL : ∀ s : F, lowerTransvection s ∈ H := fun s ↦ by
    have hconj_mem : w * upperTransvection (-s * (c ^ 2)⁻¹) * w⁻¹ ∈ H :=
      mul_mem (mul_mem hwH (hU _)) (inv_mem hwH)
    have hconj_eq : w * upperTransvection (-s * (c ^ 2)⁻¹) * w⁻¹ = lowerTransvection s := by
      apply Subtype.ext
      change (w : Matrix (Fin 2) (Fin 2) F) *
        (upperTransvection (-s * (c ^ 2)⁻¹) : Matrix (Fin 2) (Fin 2) F) *
        ((w⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
        (lowerTransvection s : Matrix (Fin 2) (Fin 2) F)
      rw [hw_mat, hw_inv_mat, ← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, upperTransvection, lowerTransvection, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨⟨by field_simp [hc]; try ring, by ring⟩,
        ⟨by field_simp [hc]; try ring, by field_simp [hc]; try ring⟩⟩
    rwa [← hconj_eq]
  rw [eq_top_iff]
  intro A _
  refine Matrix.SL2.transvection_induction (fun X ↦ X ∈ H) (fun i j hij t ↦ ?_)
    (fun X Y hX hY ↦ mul_mem hX hY) A
  rcases eq_upper_or_lowerTransvection_of_fin2 i j hij t with heq | heq
  · rw [heq]; exact hU t
  · rw [heq]; exact hL t

/-- Embedding `SL(2, R) →* GL (Fin 2) R`. -/
def sl2ToGL {R : Type*} [CommRing R] : SL(2, R) →* Matrix.GeneralLinearGroup (Fin 2) R :=
  Matrix.SpecialLinearGroup.toGL

/-- **Full `GL(2, ZMod ℓ)` Surjectivity Criterion from Local Tate Monodromy**:
If `G ≤ GL(2, ZMod ℓ)` (`ℓ` prime) has surjective determinant, contains the single upper
transvection `T = !![1, 1; 0, 1]`, and contains at least one matrix `g ∈ G` not fixing the
first basis line (`g 1 0 ≠ 0`), then `G = ⊤` (all of `GL(2, ZMod ℓ)`). -/
theorem gl2_zmod_eq_top_of_det_surjective_and_transvection {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)))
    (hdet : Function.Surjective (fun g : G ↦ Matrix.GeneralLinearGroup.det g.1))
    (hT : sl2ToGL (upperTransvection (1 : ZMod ℓ)) ∈ G)
    (hmove : ∃ g ∈ G, (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 0 ≠ 0) :
    G = ⊤ := by
  let H : Subgroup SL(2, ZMod ℓ) := G.comap sl2ToGL
  have h1 : upperTransvection (1 : ZMod ℓ) ∈ H := hT
  have hU : ∀ b : ZMod ℓ, upperTransvection b ∈ H :=
    upperTransvection_mem_of_one_mem_zmod H h1
  obtain ⟨g, hgG, hgc⟩ := hmove
  -- Scale g on the left by diag(det(g)⁻¹, 1) = g_det⁻¹? No: pick u ∈ G with det u = det g,
  -- Wait: if u ∈ G has g 1 0 ≠ 0, multiply on the left by diag(det(g)⁻¹, 1) only after getting SL2,
  -- OR pick h ∈ G? Wait: g * u⁻¹ might kill (1, 0) unless u is upper-triangular!
  -- Instead, scale g on the right or left? Wait: even simpler!
  -- Let δ = det g ∈ (ZMod ℓ)ˣ. Multiply g on the left by ANY s ∈ G? No: we don't know an
  -- upper-triangular element of det δ is in G yet!
  -- CHECK: what is g * T * g⁻¹?!
  -- DET(g * T * g⁻¹) = 1, SO g₁ := g * T * g⁻¹ LIES IN G ∩ SL(2, ZMod ℓ) = H!!
  -- AND WHAT IS (g * T * g⁻¹) 1 0?!
  -- Compute (g * T * g⁻¹) 1 0 for g = !![a, b; c, d] with det g = Δ ≠ 0:
  -- g * !![1, 1; 0, 1] * !![d, -b; -c, a] * Δ⁻¹ has (1, 0)-entry = -c² * Δ⁻¹ ≠ 0!!
  set a := (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 1
  set c := (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 0
  set d := (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 1
  set Δ : (ZMod ℓ)ˣ := Matrix.GeneralLinearGroup.det g
  have hΔ_val : (Δ : ZMod ℓ) = a * d - b * c := by
    change g.1.det = a * d - b * c
    exact Matrix.det_fin_two g.1
  have hΔ_ne : (Δ : ZMod ℓ) ≠ 0 := Δ.ne_zero
  let g_conj : SL(2, ZMod ℓ) :=
    ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
      (upperTransvection (1 : ZMod ℓ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)), by
      rw [Matrix.det_mul, Matrix.det_mul, (upperTransvection (1 : ZMod ℓ)).2, mul_one]
      change g.1.det * (g⁻¹).1.det = 1
      rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]⟩
  have hg_conj_GL : sl2ToGL g_conj = g * sl2ToGL (upperTransvection 1) * g⁻¹ := by
    ext i j
    rfl
  have hg_conj_H : g_conj ∈ H := by
    change sl2ToGL g_conj ∈ G
    rw [hg_conj_GL]
    exact mul_mem (mul_mem hgG hT) (inv_mem hgG)
  have hg_inv_mat : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
      Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
      ((Δ⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) • !![d, -b; -c, a] := by
    have hmul : (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
        (((Δ⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) • !![d, -b; -c, a]) = 1 := by
      have hinv_cancel : ((Δ⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (Δ : ZMod ℓ) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        smul_eq_mul, h01, h10, ↓reduceIte]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change a * (↑Δ⁻¹ * d) + b * (↑Δ⁻¹ * -c) = 1
        rw [show a * (↑Δ⁻¹ * d) + b * (↑Δ⁻¹ * -c) = ↑Δ⁻¹ * (a * d - b * c) by ring,
          ← hΔ_val, hinv_cancel]
      · change a * (↑Δ⁻¹ * -b) + b * (↑Δ⁻¹ * a) = 0; ring
      · change c * (↑Δ⁻¹ * d) + d * (↑Δ⁻¹ * -c) = 0; ring
      · change c * (↑Δ⁻¹ * -b) + d * (↑Δ⁻¹ * a) = 1
        rw [show c * (↑Δ⁻¹ * -b) + d * (↑Δ⁻¹ * a) = ↑Δ⁻¹ * (a * d - b * c) by ring,
          ← hΔ_val, hinv_cancel]
    have hleft := congrArg (fun M ↦ ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
        Matrix (Fin 2) (Fin 2) (ZMod ℓ)) * M) hmul
    have hg_inv_mul : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
        Matrix (Fin 2) (Fin 2) (ZMod ℓ)) * (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 1 :=
      Units.inv_mul g
    change ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) : Matrix _ _ _) *
        ((g : Matrix _ _ _) * (((Δ⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) • !![d, -b; -c, a])) =
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) : Matrix _ _ _) * 1 at hleft
    rw [← Matrix.mul_assoc, hg_inv_mul, Matrix.one_mul, Matrix.mul_one] at hleft
    exact hleft.symm
  have hg_conj_10 : (g_conj : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 0 ≠ 0 := by
    change ((g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
      (upperTransvection (1 : ZMod ℓ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
        Matrix (Fin 2) (Fin 2) (ZMod ℓ))) 1 0 ≠ 0
    rw [hg_inv_mat]
    have hentry : ((g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
        (upperTransvection (1 : ZMod ℓ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
        (((Δ⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) • !![d, -b; -c, a])) 1 0 =
        -((Δ⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * c ^ 2 := by
      simp only [upperTransvection, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      change (c * 1 + d * 0) * (↑Δ⁻¹ * d) + (c * 1 + d * 1) * (↑Δ⁻¹ * -c) = -↑Δ⁻¹ * c ^ 2
      ring
    rw [hentry]
    exact mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero Δ⁻¹)) (pow_ne_zero 2 hgc)
  have hH_top : H = ⊤ :=
    sl2_eq_top_of_upperTransvections_and_not_fixing_e0 H hU ⟨g_conj, hg_conj_H, hg_conj_10⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨y, hyG⟩, hy_det⟩ := hdet (Matrix.GeneralLinearGroup.det x)
  let s : SL(2, ZMod ℓ) :=
    ⟨((x * y⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
      Matrix (Fin 2) (Fin 2) (ZMod ℓ)), by
      change (x * y⁻¹).1.det = 1
      have hd : Matrix.GeneralLinearGroup.det (x * y⁻¹) = 1 := by
        rw [map_mul, map_inv, ← hy_det, mul_inv_cancel]
      exact congrArg Units.val hd⟩
  have hsG : sl2ToGL s ∈ G := by
    have hsH : s ∈ H := by rw [hH_top]; trivial
    exact hsH
  have hx_eq : x = sl2ToGL s * y := by
    ext i j
    change x.1 i j = ((x * y⁻¹).1 * y.1) i j
    change x.1 i j = ((x * y⁻¹ * y).1) i j
    rw [inv_mul_cancel_right]
  rw [hx_eq]
  exact mul_mem hsG hyG

/-- **Perfectness of `SL(2, ZMod ℓ)` for `ℓ ≥ 5`**:
The commutator subgroup of `SL(2, ZMod ℓ)` is `⊤` whenever `ℓ ≥ 5` is prime. -/
theorem sl2_zmod_commutator_eq_top {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ) :
    commutator SL(2, ZMod ℓ) = ⊤ := by
  have hp : Nat.Prime ℓ := Fact.out
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2sq : (2 : ZMod ℓ) ^ 2 ≠ 1 := by
    intro h1
    have h3 : ((3 : ℕ) : ZMod ℓ) = 0 := by
      have hsub : (2 : ZMod ℓ) ^ 2 - 1 = 0 := sub_eq_zero.mpr h1
      have heq3 : ((3 : ℕ) : ZMod ℓ) = (2 : ZMod ℓ) ^ 2 - 1 := by norm_num
      rw [heq3]
      exact hsub
    have hdvd : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h3
    have hle : ℓ ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact Matrix.SL2.commutator_eq_top h2 h2sq

/-- **Abelian-Quotient Rigidity of `SL(2, ZMod ℓ)` (`ℓ ≥ 5`)**:
Every group homomorphism from `SL(2, ZMod ℓ)` (`ℓ ≥ 5` prime) to a commutative group `A` is
trivial. In particular, restricting to any finite abelian field extension `F / ℚ` preserves full
`SL(2, ZMod ℓ)` Galois surjectivity, and `F(E[ℓ], μ_ℓ)` has no cyclic degree-`ℓ` Kummer
quotient `F(μ_ℓ, p^{1/ℓ})`. -/
theorem monoidHom_to_commGroup_eq_one_of_sl2_zmod {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ)
    {A : Type*} [CommGroup A] (φ : SL(2, ZMod ℓ) →* A) (g : SL(2, ZMod ℓ)) :
    φ g = 1 := by
  have hmem : g ∈ commutator SL(2, ZMod ℓ) := by
    rw [sl2_zmod_commutator_eq_top hℓ]
    trivial
  have hker : commutator SL(2, ZMod ℓ) ≤ φ.ker := by
    unfold commutator
    rw [Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact hker hmem

end Sl2BorelDichotomy

/-! ## Section 2: Vélu Exponential-vs-Polynomial Cutoff -/

section VeluExponentialCutoff

/-- **Effective Exponential-vs-Polynomial Vélu Cutoff**:
For `p ≥ 2`, `n_p ≥ 1`, any exponent `d : ℕ`, and any constant `M : ℝ`, for all sufficiently large
`ℓ : ℕ`, `M * (ℓ : ℝ) ^ d < (p : ℝ) ^ (n_p * ℓ)`. -/
theorem eventually_const_mul_pow_lt_exp_mul {p n_p d : ℕ} (hp : 2 ≤ p) (hnp : 1 ≤ n_p)
    (M : ℝ) :
    ∀ᶠ ℓ : ℕ in atTop, M * (ℓ : ℝ) ^ d < (p : ℝ) ^ (n_p * ℓ) := by
  set r : ℝ := (p : ℝ) ^ n_p
  have hr_gt_one : 1 < r := by
    dsimp only [r]
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    exact one_lt_pow₀ hp_gt (by omega : n_p ≠ 0)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hlim : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ d / r ^ ℓ) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hr_gt_one
  filter_upwards [hlim.eventually (gt_mem_nhds (one_div_pos.mpr hM'_pos))] with ℓ hℓ
  have h1 : (ℓ : ℝ) ^ d < (1 / M') * r ^ ℓ :=
    (div_lt_iff₀ (pow_pos hr_pos ℓ)).mp hℓ
  have h2 : M' * (ℓ : ℝ) ^ d < r ^ ℓ := by
    calc M' * (ℓ : ℝ) ^ d < M' * ((1 / M') * r ^ ℓ) :=
          mul_lt_mul_of_pos_left h1 hM'_pos
      _ = r ^ ℓ := by field_simp [hM'_pos.ne']
  calc M * (ℓ : ℝ) ^ d ≤ M' * (ℓ : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (le_max_left M 1) (pow_nonneg (Nat.cast_nonneg ℓ) d)
    _ < r ^ ℓ := h2
    _ = (p : ℝ) ^ (n_p * ℓ) := by dsimp only [r]; rw [← pow_mul]

end VeluExponentialCutoff

end TruthMines.MultiplicativeBsdRegulator

end
