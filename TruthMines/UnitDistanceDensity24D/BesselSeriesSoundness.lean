import TruthMines.UnitDistanceDensity24D.Spherical24DProfile
import TruthMines.UnitDistanceDensity24D.IntervalChecker
import TruthMines.Core.BesselIntervalSoundness

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.UnitDistanceDensity10D
  (omega6 omega8 abs_omega6_sub_series_le abs_omega8_sub_series_le omega10
   abs_omega10_sub_series_le)
open TruthMines.UnitDistanceDensity12D (omega12 abs_omega12_sub_series_le)
open TruthMines.UnitDistanceDensity14D (omega14 abs_omega14_sub_series_le)
open TruthMines.UnitDistanceDensity16D (omega16 abs_omega16_sub_series_le)
open TruthMines.UnitDistanceDensity18D (omega18 abs_omega18_sub_series_le)
open TruthMines.UnitDistanceDensity20D (omega20 abs_omega20_sub_series_le)
open TruthMines.Core.BesselIntervalSoundness
  (realPosHorner allGeOne allGeOne_sound realPosHorner_nonneg realPosHorner_mono evenDenList
   oddDenList besselTerm posHorner_pair_eq_series factNat factNat_eq)

open TruthMines.UnitDistanceDensity4D
open TruthMines.KernelFixedPoint

noncomputable section

/-- Upper bound on `B_SER * realPosHorner ζ ds - evalPosHorner w ds` for `0 ≤ ζ ≤ 160000`
and `0 ≤ B_SER * ζ - w ≤ 810`. -/
def errPosHorner : List Nat → ℝ
  | [] => 0
  | d :: ds => 1 + (810 / (d : ℝ)) * realPosHorner 160000 ds + (160000 / (d : ℝ)) * errPosHorner ds

/-- Fast pure-`Nat` ceiling envelope on `realPosHorner 160000 ds`. -/
def rphUbNat : List Nat → Nat
  | [] => 1
  | d :: ds => Nat.add 1 (cdivNat (Nat.mul 160000 (rphUbNat ds)) d)

/-- Fast pure-`Nat` ceiling envelope on `errPosHorner ds`. -/
def errUbNat : List Nat → Nat
  | [] => 0
  | d :: ds =>
    Nat.add 1 (cdivNat (Nat.add (Nat.mul 810 (rphUbNat ds)) (Nat.mul 160000 (errUbNat ds))) d)

theorem errPosHorner_nonneg : ∀ ds : List Nat, 0 ≤ errPosHorner ds
  | [] => by simp [errPosHorner]
  | d :: ds => by
    simp only [errPosHorner]
    have h1 : 0 ≤ realPosHorner 160000 ds := realPosHorner_nonneg (by norm_num) ds
    have h2 : 0 ≤ errPosHorner ds := errPosHorner_nonneg ds
    positivity

private theorem realPosHorner_le_rphUbNat :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) → realPosHorner 160000 ds ≤ (rphUbNat ds : ℝ)
  | [], _ => by simp [realPosHorner, rphUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have ih := realPosHorner_le_rphUbNat ds (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
    simp only [realPosHorner, rphUbNat, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    refine add_le_add le_rfl ?_
    calc (160000 / (d : ℝ)) * realPosHorner 160000 ds
      _ ≤ (160000 / (d : ℝ)) * (rphUbNat ds : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((160000 * rphUbNat ds : Nat) : ℝ) / (d : ℝ) := by push_cast; ring
      _ ≤ (cdivNat (160000 * rphUbNat ds) d : ℝ) := div_le_cdivNat _ d hd1

private theorem errPosHorner_le_errUbNat :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) → errPosHorner ds ≤ (errUbNat ds : ℝ)
  | [], _ => by simp [errPosHorner, errUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have hrest : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    have hrph := realPosHorner_le_rphUbNat ds hrest
    have ih := errPosHorner_le_errUbNat ds hrest
    simp only [errPosHorner, errUbNat, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    have h1 : (810 / (d : ℝ)) * realPosHorner 160000 ds ≤ (810 * (rphUbNat ds : ℝ)) / (d : ℝ) := by
      calc (810 / (d : ℝ)) * realPosHorner 160000 ds
        _ ≤ (810 / (d : ℝ)) * (rphUbNat ds : ℝ) := mul_le_mul_of_nonneg_left hrph (by positivity)
        _ = (810 * (rphUbNat ds : ℝ)) / (d : ℝ) := by ring
    have h2 : (160000 / (d : ℝ)) * errPosHorner ds ≤ (160000 * (errUbNat ds : ℝ)) / (d : ℝ) := by
      calc (160000 / (d : ℝ)) * errPosHorner ds
        _ ≤ (160000 / (d : ℝ)) * (errUbNat ds : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (160000 * (errUbNat ds : ℝ)) / (d : ℝ) := by ring
    have h3 : (810 * (rphUbNat ds : ℝ)) / (d : ℝ) + (160000 * (errUbNat ds : ℝ)) / (d : ℝ) ≤
        (cdivNat (810 * rphUbNat ds + 160000 * errUbNat ds) d : ℝ) := by
      rw [← add_div]
      have hcast : 810 * (rphUbNat ds : ℝ) + 160000 * (errUbNat ds : ℝ) =
          ((810 * rphUbNat ds + 160000 * errUbNat ds : Nat) : ℝ) := by push_cast; ring
      rw [hcast]
      exact div_le_cdivNat _ d hd1
    linarith

theorem evalPosHorner_sound {w : Nat} {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 160000)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * ζ) (hw_lo : (B_SER : ℝ) * ζ - (w : ℝ) ≤ 810) :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) →
      (evalPosHorner w ds : ℝ) ≤ (B_SER : ℝ) * realPosHorner ζ ds ∧
      (B_SER : ℝ) * realPosHorner ζ ds - (evalPosHorner w ds : ℝ) ≤ errPosHorner ds
  | [], _ => by
    simp [evalPosHorner, realPosHorner, errPosHorner]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have hds_rest : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    rcases evalPosHorner_sound hζ0 hζ hw_hi hw_lo ds hds_rest with ⟨hacc_hi, hacc_lo⟩
    generalize hacc_eq : evalPosHorner w ds = acc at hacc_hi hacc_lo
    simp only [evalPosHorner, nat_add_def, nat_div_def, nat_mul_def, hacc_eq,
      realPosHorner, errPosHorner, Nat.cast_add]
    have hBS_pos : (0 : ℝ) < (B_SER : ℝ) := by unfold B_SER; positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd1)
    have hdBS_pos : (0 : ℝ) < (d : ℝ) * (B_SER : ℝ) := mul_pos hd_pos hBS_pos
    have hdBS_nat : 1 ≤ d * B_SER := by unfold B_SER; omega
    have hdiv := nat_div_sub_le_one (w * acc) (d * B_SER) hdBS_nat
    simp only [Nat.cast_mul] at hdiv
    have hR_nn : 0 ≤ realPosHorner ζ ds := realPosHorner_nonneg hζ0 ds
    have hR_le : realPosHorner ζ ds ≤ realPosHorner 160000 ds := realPosHorner_mono hζ0 hζ ds
    have hacc_nn : (0 : ℝ) ≤ (acc : ℝ) := Nat.cast_nonneg acc
    have hprod_hi : (w : ℝ) * (acc : ℝ) ≤ ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) :=
      mul_le_mul hw_hi hacc_hi hacc_nn (mul_nonneg hBS_pos.le hζ0)
    have hquot_hi : ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) ≤
        (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) := by
      calc ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ))
        _ ≤ (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds)) / ((d : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_hi hdBS_pos.le
        _ = (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) := by
            field_simp [hBS_pos.ne', hd_pos.ne']
    have hprod_lo :
        ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ) ≤
          810 * ((B_SER : ℝ) * realPosHorner 160000 ds) +
            ((B_SER : ℝ) * 160000) * errPosHorner ds := by
      have hid :
          ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ) =
            ((B_SER : ℝ) * ζ - (w : ℝ)) * ((B_SER : ℝ) * realPosHorner ζ ds) +
              (w : ℝ) * ((B_SER : ℝ) * realPosHorner ζ ds - (acc : ℝ)) := by ring
      rw [hid]
      have ht1 : ((B_SER : ℝ) * ζ - (w : ℝ)) * ((B_SER : ℝ) * realPosHorner ζ ds) ≤
          810 * ((B_SER : ℝ) * realPosHorner 160000 ds) :=
        mul_le_mul hw_lo (mul_le_mul_of_nonneg_left hR_le hBS_pos.le)
          (mul_nonneg hBS_pos.le hR_nn) (by norm_num)
      have hw_160000 : (w : ℝ) ≤ (B_SER : ℝ) * 160000 :=
        hw_hi.trans (mul_le_mul_of_nonneg_left hζ hBS_pos.le)
      have ht2 : (w : ℝ) * ((B_SER : ℝ) * realPosHorner ζ ds - (acc : ℝ)) ≤
          ((B_SER : ℝ) * 160000) * errPosHorner ds :=
        mul_le_mul hw_160000 hacc_lo (by linarith) (by positivity)
      linarith
    have hquot_lo :
        (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
          ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) ≤
          (810 / (d : ℝ)) * realPosHorner 160000 ds + (160000 / (d : ℝ)) * errPosHorner ds := by
      have hrew :
          (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
            ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) =
          (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
            ((d : ℝ) * (B_SER : ℝ)) := by
        field_simp [hBS_pos.ne', hd_pos.ne']
      rw [hrew]
      calc (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
              ((d : ℝ) * (B_SER : ℝ))
        _ ≤ (810 * ((B_SER : ℝ) * realPosHorner 160000 ds) +
              ((B_SER : ℝ) * 160000) * errPosHorner ds) / ((d : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_lo hdBS_pos.le
        _ = (810 / (d : ℝ)) * realPosHorner 160000 ds + (160000 / (d : ℝ)) * errPosHorner ds := by
            field_simp [hBS_pos.ne', hd_pos.ne']
    refine ⟨?_, ?_⟩
    · linarith [hdiv.1, hquot_hi]
    · linarith [hdiv.2, hquot_lo]

theorem evalSeriesUW_sound {nuPlus1 u w : Nat} (hnu : 1 ≤ nuPlus1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 400)
    (hu_hi : (u : ℝ) ≤ (B_SER : ℝ) * z) (hu_lo : (B_SER : ℝ) * z - (u : ℝ) ≤ 1)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2) (hw_lo : (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ 810)
    (evenDens oddDens : List Nat)
    (heven : ∀ d ∈ evenDens, 1 ≤ d) (hodd : ∀ d ∈ oddDens, 1 ≤ d) :
    |(evalSeriesUW nuPlus1 evenDens oddDens u w).toReal -
      (B_EVAL : ℝ) * (realPosHorner (z ^ 2) evenDens -
        (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens)| ≤
      1 + (errPosHorner evenDens + 1 +
            (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
          (SER_TO_EVAL : ℝ) := by
  have hz2_0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hz2_le : z ^ 2 ≤ 160000 := by nlinarith
  rcases evalPosHorner_sound hz2_0 hz2_le hw_hi hw_lo evenDens heven with ⟨hev_hi, hev_lo⟩
  rcases evalPosHorner_sound hz2_0 hz2_le hw_hi hw_lo oddDens hodd with ⟨hod0_hi, hod0_lo⟩
  unfold evalSeriesUW
  dsimp only
  generalize hev_eq : evalPosHorner w evenDens = ev at hev_hi hev_lo ⊢
  generalize hod0_eq : evalPosHorner w oddDens = od0 at hod0_hi hod0_lo ⊢
  simp only [nat_mul_def, nat_div_def, nat_sub_def]
  generalize hod_eq : (u * od0) / (nuPlus1 * B_SER) = od
  have hBS_pos : (0 : ℝ) < (B_SER : ℝ) := by unfold B_SER; positivity
  have hnu_pos : (0 : ℝ) < (nuPlus1 : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hnu)
  have hnuBS_pos : (0 : ℝ) < (nuPlus1 : ℝ) * (B_SER : ℝ) := mul_pos hnu_pos hBS_pos
  have hnuBS_nat : 1 ≤ nuPlus1 * B_SER := by unfold B_SER; omega
  have hdiv_od := nat_div_sub_le_one (u * od0) (nuPlus1 * B_SER) hnuBS_nat
  rw [hod_eq] at hdiv_od
  simp only [Nat.cast_mul] at hdiv_od
  have hRodd_nn : 0 ≤ realPosHorner (z ^ 2) oddDens := realPosHorner_nonneg hz2_0 oddDens
  have hRodd_le : realPosHorner (z ^ 2) oddDens ≤ realPosHorner 160000 oddDens :=
    realPosHorner_mono hz2_0 hz2_le oddDens
  have hod_hi : (od : ℝ) ≤ (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) := by
    have hprod : (u : ℝ) * (od0 : ℝ) ≤
        ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) :=
      mul_le_mul hu_hi hod0_hi (Nat.cast_nonneg _) (mul_nonneg hBS_pos.le hz0)
    have hq : ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) ≤
        (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) := by
      calc ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ))
        _ ≤ (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens)) /
              ((nuPlus1 : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod hnuBS_pos.le
        _ = (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) := by
            field_simp [hBS_pos.ne', hnu_pos.ne']
    linarith [hdiv_od.1, hq]
  have hod_lo :
      (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) - (od : ℝ) ≤
        1 + (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
    have hprod_lo :
        ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ) ≤
          1 * ((B_SER : ℝ) * realPosHorner 160000 oddDens) +
            ((B_SER : ℝ) * 400) * errPosHorner oddDens := by
      have hid :
          ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ) =
          ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) +
            (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens - (od0 : ℝ)) := by ring
      rw [hid]
      have ht1 : ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) ≤
          1 * ((B_SER : ℝ) * realPosHorner 160000 oddDens) :=
        mul_le_mul hu_lo (mul_le_mul_of_nonneg_left hRodd_le hBS_pos.le)
          (mul_nonneg hBS_pos.le hRodd_nn) zero_le_one
      have hu_400 : (u : ℝ) ≤ (B_SER : ℝ) * 400 :=
        hu_hi.trans (mul_le_mul_of_nonneg_left hz hBS_pos.le)
      have ht2 : (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens - (od0 : ℝ)) ≤
          ((B_SER : ℝ) * 400) * errPosHorner oddDens :=
        mul_le_mul hu_400 hod0_lo (by linarith) (by positivity)
      linarith
    have hq_lo :
        (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) -
          ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) ≤
        (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
      have hrew :
          (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) -
            ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) =
          (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ)) /
            ((nuPlus1 : ℝ) * (B_SER : ℝ)) := by
        field_simp [hBS_pos.ne', hnu_pos.ne']
      rw [hrew]
      calc (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ)) /
              ((nuPlus1 : ℝ) * (B_SER : ℝ))
        _ ≤ (1 * ((B_SER : ℝ) * realPosHorner 160000 oddDens) +
              ((B_SER : ℝ) * 400) * errPosHorner oddDens) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_lo hnuBS_pos.le
        _ = (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
            field_simp [hBS_pos.ne', hnu_pos.ne']
    linarith [hdiv_od.2, hq_lo]
  have hres_div :
      |(if Nat.ble od ev then sOfNat ((ev - od) / SER_TO_EVAL)
        else (⟨true, (od - ev) / SER_TO_EVAL⟩ : SInt)).toReal -
        ((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ)| ≤ 1 := by
    have hSTL : 1 ≤ SER_TO_EVAL := by unfold SER_TO_EVAL; omega
    by_cases hle : od ≤ ev
    · have hble : Nat.ble od ev = true := Nat.ble_eq.mpr hle
      simp only [hble, ↓reduceIte, sOfNat_toReal]
      have hdiv := nat_div_sub_le_one (ev - od) SER_TO_EVAL hSTL
      rw [Nat.cast_sub hle] at hdiv
      rw [abs_le]
      exact ⟨by linarith [hdiv.2], by linarith [hdiv.1]⟩
    · have hble : Nat.ble od ev = false := Bool.eq_false_iff.mpr fun h => hle (Nat.ble_eq.mp h)
      simp only [hble, Bool.false_eq_true, ↓reduceIte, SInt.toReal]
      have hle' : ev ≤ od := Nat.le_of_lt (Nat.lt_of_not_le hle)
      have hdiv := nat_div_sub_le_one (od - ev) SER_TO_EVAL hSTL
      rw [Nat.cast_sub hle'] at hdiv
      have hneg : ((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) =
          -(((od : ℝ) - (ev : ℝ)) / (SER_TO_EVAL : ℝ)) := by ring
      rw [hneg, abs_le]
      exact ⟨by linarith [hdiv.1], by linarith [hdiv.2]⟩
  have hscale : (B_SER : ℝ) / (SER_TO_EVAL : ℝ) = (B_EVAL : ℝ) := by
    unfold B_SER SER_TO_EVAL B_EVAL; norm_num
  have hSTL_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
  have hdiff_err :
      |((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) -
        (B_EVAL : ℝ) * (realPosHorner (z ^ 2) evenDens -
          (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens)| ≤
      (errPosHorner evenDens + 1 +
        (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
        (SER_TO_EVAL : ℝ) := by
    have hrew :
        ((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) -
          (B_EVAL : ℝ) * (realPosHorner (z ^ 2) evenDens -
            (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) =
        (((ev : ℝ) - (B_SER : ℝ) * realPosHorner (z ^ 2) evenDens) -
          ((od : ℝ) - (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens))) /
          (SER_TO_EVAL : ℝ) := by
      rw [← hscale]; field_simp [hSTL_pos.ne', hnu_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hSTL_pos]
    refine div_le_div_of_nonneg_right ?_ hSTL_pos.le
    have hE1 : 0 ≤ errPosHorner evenDens := errPosHorner_nonneg evenDens
    have hE2 : 0 ≤ (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
      have h1 := realPosHorner_nonneg (by norm_num : (0 : ℝ) ≤ 160000) oddDens
      have h2 := errPosHorner_nonneg oddDens
      positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  exact (abs_sub_le _ _ _).trans (add_le_add hres_div hdiff_err)

private def checkSeriesErrUb (nuPlus1 : Nat) (evenDens oddDens : List Nat) : Bool :=
  Nat.ble
    (Nat.mul 10
      (Nat.add (Nat.add (errUbNat evenDens) 1)
        (cdivNat (Nat.add (rphUbNat oddDens) (Nat.mul 400 (errUbNat oddDens))) nuPlus1)))
    (Nat.mul 9 SER_TO_EVAL)

private theorem seriesUW_err_le_19_div_10 {nuPlus1 : Nat} (hnu : 1 ≤ nuPlus1)
    (evenDens oddDens : List Nat)
    (heven : allGeOne evenDens = true) (hodd : allGeOne oddDens = true)
    (hcheck : checkSeriesErrUb nuPlus1 evenDens oddDens = true) :
    1 + (errPosHorner evenDens + 1 +
          (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
        (SER_TO_EVAL : ℝ) ≤ 19 / 10 := by
  have he1 := errPosHorner_le_errUbNat evenDens (allGeOne_sound heven)
  have hr2 := realPosHorner_le_rphUbNat oddDens (allGeOne_sound hodd)
  have he2 := errPosHorner_le_errUbNat oddDens (allGeOne_sound hodd)
  have hnu_pos : (0 : ℝ) < (nuPlus1 : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hnu)
  have hSTL_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
  have hdiv : (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) ≤
      (cdivNat (rphUbNat oddDens + 400 * errUbNat oddDens) nuPlus1 : ℝ) := by
    calc (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)
      _ ≤ ((rphUbNat oddDens + 400 * errUbNat oddDens : Nat) : ℝ) / (nuPlus1 : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hnu_pos.le
          push_cast; linarith
      _ ≤ _ := div_le_cdivNat _ _ hnu
  unfold checkSeriesErrUb at hcheck
  simp only [Nat.ble_eq, nat_mul_def, nat_add_def] at hcheck
  have hcheckR : (10 : ℝ) * ((errUbNat evenDens : ℝ) + 1 +
      (cdivNat (rphUbNat oddDens + 400 * errUbNat oddDens) nuPlus1 : ℝ)) ≤
      9 * (SER_TO_EVAL : ℝ) := by exact_mod_cast hcheck
  have hnum : (errPosHorner evenDens + 1 +
      (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
      (SER_TO_EVAL : ℝ) ≤ 9 / 10 := by
    rw [div_le_iff₀ hSTL_pos]
    linarith
  linarith

private theorem uw_small_bounds {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let z : ℝ := y ^ 2 / 4
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    0 ≤ y ∧ y < 40 ∧ 0 ≤ z ∧ z ≤ 400 ∧
    (u : ℝ) ≤ (B_SER : ℝ) * z ∧ (B_SER : ℝ) * z - (u : ℝ) ≤ 1 ∧
    (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2 ∧ (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ 810 := by
  dsimp only
  have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hdy)
  have hy0 : 0 ≤ (n : ℝ) / (dy : ℝ) := div_nonneg (Nat.cast_nonneg n) hdy_pos.le
  have hy16 : (n : ℝ) / (dy : ℝ) < 40 := by
    rw [div_lt_iff₀ hdy_pos]
    exact_mod_cast hlt
  have hz0 : 0 ≤ ((n : ℝ) / (dy : ℝ)) ^ 2 / 4 := by positivity
  have hz400 : ((n : ℝ) / (dy : ℝ)) ^ 2 / 4 ≤ 400 := by nlinarith
  have hden_nat : 1 ≤ 4 * (dy * dy) := by nlinarith
  have hdiv_u := nat_div_sub_le_one (B_SER * (n * n)) (4 * (dy * dy)) hden_nat
  have hu_ident :
      ((B_SER * (n * n) : Nat) : ℝ) / ((4 * (dy * dy) : Nat) : ℝ) =
        (B_SER : ℝ) * (((n : ℝ) / (dy : ℝ)) ^ 2 / 4) := by
    push_cast
    field_simp [hdy_pos.ne']
  rw [hu_ident] at hdiv_u
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hdiv_u ⊢
  generalize hz_eq : ((n : ℝ) / (dy : ℝ)) ^ 2 / 4 = z at hdiv_u hz0 hz400 ⊢
  have hu_hi : (u : ℝ) ≤ (B_SER : ℝ) * z := by linarith [hdiv_u.1]
  have hu_lo : (B_SER : ℝ) * z - (u : ℝ) ≤ 1 := hdiv_u.2
  have hBS_nat : 1 ≤ B_SER := by unfold B_SER; omega
  have hBS_pos : (0 : ℝ) < (B_SER : ℝ) := by unfold B_SER; positivity
  have hdiv_w := nat_div_sub_le_one (u * u) B_SER hBS_nat
  simp only [Nat.cast_mul] at hdiv_w
  have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  have hsq_hi : ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) ≤ (B_SER : ℝ) * z ^ 2 := by
    have h1 : (u : ℝ) * (u : ℝ) ≤ ((B_SER : ℝ) * z) * ((B_SER : ℝ) * z) :=
      mul_le_mul hu_hi hu_hi hu_nn (mul_nonneg hBS_pos.le hz0)
    calc ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ)
      _ ≤ (((B_SER : ℝ) * z) * ((B_SER : ℝ) * z)) / (B_SER : ℝ) :=
          div_le_div_of_nonneg_right h1 hBS_pos.le
      _ = (B_SER : ℝ) * z ^ 2 := by field_simp [hBS_pos.ne']
  have hsq_lo : (B_SER : ℝ) * z ^ 2 - ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) ≤ 800 := by
    have hrew : (B_SER : ℝ) * z ^ 2 - ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) =
        (((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * z + (u : ℝ))) / (B_SER : ℝ) := by
      field_simp [hBS_pos.ne']; ring
    rw [hrew, div_le_iff₀ hBS_pos]
    have hsum : (B_SER : ℝ) * z + (u : ℝ) ≤ 800 * (B_SER : ℝ) := by nlinarith
    nlinarith [hdiv_u.1, hdiv_u.2]
  exact ⟨hy0, hy16, hz0, hz400, hu_hi, hu_lo,
    by linarith [hdiv_w.1, hsq_hi], by linarith [hdiv_w.2, hsq_lo]⟩

private theorem fact90_trunc_ble :
    Nat.ble (Nat.mul B_EVAL (Nat.pow 400 90))
            (Nat.mul 3 (Nat.mul (factNat 90) (factNat 90))) = true := by
  decide +kernel

private theorem fact90_trunc_nat :
    B_EVAL * 400 ^ 90 ≤ 3 * (Nat.factorial 90 * Nat.factorial 90) := by
  have h := Nat.ble_eq.mp fact90_trunc_ble
  simp only [nat_mul_def, factNat_eq] at h
  exact h

private theorem trunc90_bound {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 400) :
    (B_EVAL : ℝ) * (z ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ))) ≤ 3 := by
  have hz90 : z ^ 90 ≤ (400 : ℝ) ^ 90 := pow_le_pow_left₀ hz0 hz 90
  have hnat : (B_EVAL : ℝ) * (400 : ℝ) ^ 90 ≤
      3 * ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
    exact_mod_cast fact90_trunc_nat
  have hf_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ) := by
    have h90 : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    exact mul_pos h90 h90
  have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  rw [mul_div_assoc', div_le_iff₀ hf_pos]
  calc (B_EVAL : ℝ) * z ^ 90
    _ ≤ (B_EVAL : ℝ) * (400 : ℝ) ^ 90 := mul_le_mul_of_nonneg_left hz90 hBLO_nn
    _ ≤ 3 * ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := hnat


private theorem small_series_sound (ν : Nat) (f : ℝ → ℝ) (c : ℝ)
    (hc : (ν.factorial : ℝ) = c)
    (hden : ν.factorial * Nat.factorial 90 ≤ Nat.factorial (90 + ν))
    (hseries : ∀ x : ℝ,
      |f x - ∑ m ∈ Finset.range 90, (-1 : ℝ) ^ m * c * (x ^ 2 / 4) ^ m /
        ((m.factorial : ℝ) * ((m + ν).factorial : ℝ))| ≤
        c * (x ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * ((90 + ν).factorial : ℝ)))
    (he : allGeOne (evenDenList ν 0 44) = true)
    (ho : allGeOne (oddDenList ν 0 44) = true)
    (hcheck : checkSeriesErrUb (ν + 1) (evenDenList ν 0 44) (oddDenList ν 0 44) = true)
    {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW (ν + 1) (evenDenList ν 0 44) (oddDenList ν 0 44) u w).toReal -
      (B_EVAL : ℝ) * f y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have hν : 1 ≤ ν + 1 := by omega
  have heval := (evalSeriesUW_sound hν hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    _ _ (allGeOne_sound he) (allGeOne_sound ho)).trans
      (seriesUW_err_le_19_div_10 hν _ _ he ho hcheck)
  rw [posHorner_pair_eq_series, show 2 * (44 + 1) = 90 by rfl] at heval
  have hp : ∑ m ∈ Finset.range 90, (-1 : ℝ) ^ m * besselTerm ν m (y ^ 2 / 4) =
      ∑ m ∈ Finset.range 90, (-1 : ℝ) ^ m * c * (y ^ 2 / 4) ^ m /
        ((m.factorial : ℝ) * ((m + ν).factorial : ℝ)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold besselTerm
    rw [hc]
    ring
  rw [hp] at heval
  have hd : c * (Nat.factorial 90 : ℝ) ≤ ((90 + ν).factorial : ℝ) := by
    rw [← hc]
    exact_mod_cast hden
  have h90 : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hν90 : (0 : ℝ) < ((90 + ν).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb := (hseries y).trans (show c * (y ^ 2 / 4) ^ 90 /
      ((Nat.factorial 90 : ℝ) * ((90 + ν).factorial : ℝ)) ≤
      (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) from by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (y ^ 2 / 4) ^ 90 * (Nat.factorial 90 : ℝ) by positivity) using 1 <;> ring)
  have ht := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) B_EVAL)).trans
    (trunc90_bound hz0 hz400)
  refine (abs_sub_le _ _ _).trans ((add_le_add heval ?_).trans
    (show (19 : ℝ) / 10 + 3 ≤ 6 by norm_num))
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
  exact ht

theorem small_j0_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 1 j0EvenDens j0OddDens u w).toReal - (B_EVAL : ℝ) * besselJ 0 y| ≤ 6 := by
  refine small_series_sound 0 (besselJ 0) 1 (by norm_num) (by decide +kernel)
    ?_ rfl rfl (by decide +kernel) hdy hlt
  intro x
  simpa only [besselJ0Series, Nat.add_zero, mul_one, one_mul, pow_two] using
    abs_besselJ_zero_sub_series_le 90 x

theorem small_om4_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 2 om4EvenDens om4OddDens u w).toReal - (B_EVAL : ℝ) * omega4 y| ≤ 6 := by
  refine small_series_sound 1 omega4 1 (by norm_num) (by decide +kernel)
    ?_ rfl rfl (by decide +kernel) hdy hlt
  intro x
  simpa only [omega4Series, mul_one, one_mul] using abs_omega4_sub_series_le 90 x

theorem small_om6_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 3 om6EvenDens om6OddDens u w).toReal - (B_EVAL : ℝ) * omega6 y| ≤ 6 := by
  exact small_series_sound 2 omega6 2
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega6_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om8_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 4 om8EvenDens om8OddDens u w).toReal - (B_EVAL : ℝ) * omega8 y| ≤ 6 := by
  exact small_series_sound 3 omega8 6
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega8_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om10_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 5 om10EvenDens om10OddDens u w).toReal - (B_EVAL : ℝ) * omega10 y| ≤ 6 := by
  exact small_series_sound 4 omega10 24
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega10_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om12_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 6 om12EvenDens om12OddDens u w).toReal - (B_EVAL : ℝ) * omega12 y| ≤ 6 := by
  exact small_series_sound 5 omega12 120
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega12_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om14_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 7 om14EvenDens om14OddDens u w).toReal - (B_EVAL : ℝ) * omega14 y| ≤ 6 := by
  exact small_series_sound 6 omega14 720
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega14_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om16_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 8 om16EvenDens om16OddDens u w).toReal - (B_EVAL : ℝ) * omega16 y| ≤ 6 := by
  exact small_series_sound 7 omega16 5040
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega16_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om18_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 9 om18EvenDens om18OddDens u w).toReal - (B_EVAL : ℝ) * omega18 y| ≤ 6 := by
  exact small_series_sound 8 omega18 40320
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega18_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om20_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 10 om20EvenDens om20OddDens u w).toReal - (B_EVAL : ℝ) * omega20 y| ≤ 6 := by
  exact small_series_sound 9 omega20 362880
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega20_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om22_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 11 om22EvenDens om22OddDens u w).toReal - (B_EVAL : ℝ) * omega22 y| ≤ 6 := by
  exact small_series_sound 10 omega22 3628800
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega22_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om24_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 12 om24EvenDens om24OddDens u w).toReal - (B_EVAL : ℝ) * omega24 y| ≤ 6 := by
  exact small_series_sound 11 omega24 39916800
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega24_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

end

end TruthMines.UnitDistanceDensity24D
