/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.FiniteLevelLifting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Compatible finite torsion basis towers

The existing analytic division maps have an identical prime-power lifting
argument over the actual elliptic torsion subgroup. A compatible basis tower
also gives the actual finite Galois matrix reduction. These are the common
algebraic parts of the existing rational, number-field and CM proofs.
-/

public noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- An injective compatible family of finite torsion coordinates is bijective
at all prime-power levels once an actual basis is available at the first level. -/
theorem torsionHom_bijective_ellLvl_of_baseEquiv
    {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (ℓ : ℕ) [NeZero ℓ]
    (T : ∀ n : ℕ, (Fin 2 → ZMod (ellLvl ℓ n)) →+ torsionAddSubgroup W (ellLvl ℓ n))
    (Ψ_p : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup W ℓ)
    (hinj : ∀ n, Function.Injective (T n))
    (hdiv : ∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ (n + 1))),
      (ellLvl ℓ (n + 1) / ellLvl ℓ n) • (T (n + 1) v).1 =
        (T n (fun j ↦ (v j).cast)).1)
    (hmul : ∀ (n : ℕ) (u : Fin 2 → ZMod ℓ),
      (T (n + 1) (fun j ↦ ((ellLvl ℓ (n + 1) / ℓ : ℕ) : ZMod (ellLvl ℓ (n + 1))) *
        ((u j).val : ZMod (ellLvl ℓ (n + 1))))).1 = (T 0 u).1) :
    ∀ n : ℕ, Function.Bijective (T n) := by
  classical
  have hbij_1 : Function.Bijective (T 0) := by
    have hinj_comp : Function.Injective (Ψ_p.symm.toAddMonoidHom.comp (T 0)) :=
      Ψ_p.symm.injective.comp (hinj 0)
    have hbij_comp : Function.Bijective (Ψ_p.symm.toAddMonoidHom.comp (T 0)) :=
      Finite.injective_iff_bijective.mp hinj_comp
    refine ⟨hinj 0, fun P ↦ ?_⟩
    obtain ⟨v, hv⟩ := hbij_comp.2 (Ψ_p.symm P)
    exact ⟨v, Ψ_p.symm.injective hv⟩
  intro n
  induction n with
  | zero => exact hbij_1
  | succ n ih =>
    refine ⟨hinj (n + 1), ?_⟩
    rintro ⟨P, hP⟩
    have hℓP_tors : ℓ • P ∈ torsionAddSubgroup W
        (ellLvl ℓ n) := by
      change (ellLvl ℓ n) • (ℓ • P) = 0
      rw [← mul_nsmul', ← ellLvl_succ]
      exact hP
    obtain ⟨v, hv⟩ := ih.2 ⟨ℓ • P, hℓP_tors⟩
    let w : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun j ↦ ((v j).val : ZMod (ellLvl ℓ (n + 1)))
    have hdvd_n : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot_n : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos (Nat.pos_of_ne_zero (NeZero.ne ℓ)) n)
    have hℓw : ℓ • (T (n + 1) w).1 = ℓ • P := by
      have h1 := hdiv n w
      rw [hquot_n] at h1
      rw [h1]
      have hcast_w : (fun j : Fin 2 ↦ (w j).cast) = v := by
        ext j; dsimp [w]; rw [ZMod.cast_natCast hdvd_n, ZMod.natCast_zmod_val]
      rw [hcast_w, hv]
    have hdiff_tors : P - (T (n + 1) w).1 ∈
        torsionAddSubgroup W ℓ := by
      change ℓ • (P - (T (n + 1) w).1) = 0
      have hsub_add : P = (P - (T (n + 1) w).1) +
          (T (n + 1) w).1 := by abel
      have hadd := congrArg (fun X ↦ ℓ • X) hsub_add
      rw [nsmul_add, ← hℓw] at hadd
      exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
    obtain ⟨u, hu⟩ := hbij_1.2 ⟨P - (T (n + 1) w).1, hdiff_tors⟩
    let w' : Fin 2 → ZMod (ellLvl ℓ (n + 1)) :=
      fun j ↦ ((ellLvl ℓ (n + 1) / ℓ : ℕ) : ZMod (ellLvl ℓ (n + 1))) *
        ((u j).val : ZMod (ellLvl ℓ (n + 1)))
    refine ⟨w + w', Subtype.ext ?_⟩
    rw [map_add, AddSubgroup.coe_add, hmul n u, hu]
    dsimp; abel

/-- Scalar division between actual torsion bases implies finite-level
compatibility of the associated Galois matrices. -/
theorem galoisTorsionRep_map_ellLvl_of_nsmul
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : ∀ n : ℕ, (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
      torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (n : ℕ)
    (hstep : ∀ v : Fin 2 → ZMod (ellLvl ℓ (n + 1)),
      ℓ • (Ψ (n + 1) v).1 = (Ψ n (fun j ↦ (v j).cast)).1)
    (σ : GQ) :
    (galoisTorsionRep (Ψ (n + 1)) σ).val.map
      (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
    (galoisTorsionRep (Ψ n) σ).val := by
  let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
  ext a b
  set col_b := (galoisTorsionRep (Ψ (n + 1)) σ).val.mulVec (Pi.single b 1)
  have hpt_hi : Point.map σ.toAlgHom (Ψ (n + 1) (Pi.single b 1)).1 =
      (Ψ (n + 1) col_b).1 :=
    (galoisTorsionRep_mulVec_iff (Ψ (n + 1)) σ (Pi.single b 1) col_b).mp rfl
  have hpt_lo := congrArg (fun P ↦ ℓ • P) hpt_hi
  rw [← map_nsmul] at hpt_lo
  have hlhs : ℓ • (Ψ (n + 1) (Pi.single b 1)).1 = (Ψ n (Pi.single b 1)).1 := by
    have h := hstep (Pi.single b 1)
    refine h.trans (congrArg Subtype.val (congrArg (Ψ n) ?_))
    ext j; by_cases hj : j = b <;> simp [hj]
  have hrhs : ℓ • (Ψ (n + 1) col_b).1 = (Ψ n (fun j ↦ φ (col_b j))).1 :=
    hstep col_b
  rw [hlhs, hrhs] at hpt_lo
  have hmv_lo := (galoisTorsionRep_mulVec_iff (Ψ n) σ (Pi.single b 1)
    (fun j ↦ φ (col_b j))).mpr hpt_lo
  have ha := congrFun hmv_lo a
  rw [Matrix.mulVec_single_one] at ha
  have hcol_a : col_b a = (galoisTorsionRep (Ψ (n + 1)) σ).val a b := by
    dsimp [col_b]; rw [Matrix.mulVec_single_one]; rfl
  change φ ((galoisTorsionRep (Ψ (n + 1)) σ).val a b) =
    (galoisTorsionRep (Ψ n) σ).val a b
  rw [← hcol_a]; exact ha.symm

/-- It suffices to know scalar division on the two displayed basis vectors. -/
theorem galoisTorsionRep_map_ellLvl_of_basis_step
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : ∀ n : ℕ, (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
      torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (n : ℕ)
    (hstep : ∀ b : Fin 2, ℓ • (Ψ (n + 1) (Pi.single b 1)).1 =
      (Ψ n (Pi.single b 1)).1)
    (σ : GQ) :
    (galoisTorsionRep (Ψ (n + 1)) σ).val.map
      (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
    (galoisTorsionRep (Ψ n) σ).val := by
  apply galoisTorsionRep_map_ellLvl_of_nsmul Ψ n ?_ σ
  intro v
  let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
  change ℓ • (Ψ (n + 1) v).1 = (Ψ n (fun j ↦ φ (v j))).1
  have hv_hi : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext j; fin_cases j <;> simp
  have hv_lo : (fun j ↦ φ (v j)) =
      φ (v 0) • Pi.single 0 1 + φ (v 1) • Pi.single 1 1 := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hv_hi]
  rw [map_add, AddSubgroup.coe_add, nsmul_add,
    show v 0 • (Pi.single (0 : Fin 2) (1 : ZMod (ellLvl ℓ (n + 1)))) =
      (v 0).val • Pi.single 0 1 by ext j; simp [nsmul_eq_mul],
    show v 1 • (Pi.single (1 : Fin 2) (1 : ZMod (ellLvl ℓ (n + 1)))) =
      (v 1).val • Pi.single 1 1 by ext j; simp [nsmul_eq_mul],
    map_nsmul, map_nsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul,
    smul_comm ℓ (v 0).val, smul_comm ℓ (v 1).val,
    hstep 0, hstep 1]
  conv_rhs => rw [hv_lo]
  rw [map_add, AddSubgroup.coe_add,
    show φ (v 0) • (Pi.single (0 : Fin 2) (1 : ZMod (ellLvl ℓ n))) =
      ((v 0).val : ZMod (ellLvl ℓ n)) • Pi.single 0 1 by
        ext j; simp [φ, ZMod.castHom_apply],
    show φ (v 1) • (Pi.single (1 : Fin 2) (1 : ZMod (ellLvl ℓ n))) =
      ((v 1).val : ZMod (ellLvl ℓ n)) • Pi.single 1 1 by
        ext j; simp [φ, ZMod.castHom_apply]]
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul, AddSubgroup.coe_nsmul]

end TruthMines.Core.NumberTheory.EllipticArithmetic
