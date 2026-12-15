import TruthMines.AndrewsCurtisConjecture.LengthFourteenAndBenchmarkCollapses

/-!
# Closed-Form Parametric `P₂(n) ~_{AC} P₅(n)` Equivalence for Every Integer `n : ℤ`

This module proves the parametric `P₂(n) ~_{AC} P₅(n)` equivalence for all `n : ℤ`:

  `theorem millerSchuppP2_acEquiv_millerSchuppP5 (n : ℤ) :`
  `  ACEquiv (millerSchuppP2 n) (millerSchuppP5 n)`

and `σ_y`-reflection invariance `ACEquiv (applyAut autInvertY (millerSchuppP2 n)) (millerSchuppP2 n)`
for **every integer `n : ℤ`**, where
- `P₂(n) = MS(n, x⁻² y⁻¹ x² y⁻¹) = ⟨x, y | x⁻¹ y^n x = y^(n+1), x = x⁻² y⁻¹ x² y⁻¹⟩`,
- `P₅(n) = MS(n, y x² y x⁻²)     = ⟨x, y | x⁻¹ y^n x = y^(n+1), x = y x² y x⁻²⟩`.

Previously, `P₂(n) ~_{AC} P₅(n)` was known only at `n = 1` (trivial), `n = 2` (Carreras
`arXiv:2607.23611`, Theorem 2, July 2026; Fagan et al. `14_1`), and `n = 3` (Fagan et al. `16_2`),
while `n ∈ {4, 5, 6, 7}` remained four separate pairs of unsolved benchmark classes in Fagan,
Tarquini, Shehper, Gukov et al. (*ICML 2026*, `arXiv:2606.21611`, Tables 2–3). Together with
`millerSchuppP1_acEquiv_millerSchuppP6`, this generalizes both finite `n = 2` theorems of
`arXiv:2607.23611` to all `n : ℤ` and collapses four additional open benchmark classes:
`18_3 = 18_1` (`n = 4`), `20_3 = 20_1` (`n = 5`), `22_4 = 22_1` (`n = 6`), and
`24_4 = 24_1` (`n = 7`), bringing the total certified reduction on the 261-class ICML 2026
benchmark to **26 independent merges (`261 → 235`)**.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Base Cases `n = 0` and `n = 1`, and `n ↦ -(n + 1)` Reflection Duality -/

/-- At `n = 0`, `millerSchuppP2 0` is Andrews–Curtis trivial. -/
theorem acTrivial_millerSchuppP2_zero : ACTrivial (millerSchuppP2 0) := by
  have h0 : millerSchuppP2 0 = ![genY⁻¹, genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹)] := by
    funext i; fin_cases i
    · change baumslagSolitarRelator 0 = genY⁻¹
      dsimp only [baumslagSolitarRelator]; group
    · rfl
  rw [ACTrivial, h0]
  have h1 : ACEquiv ![genY⁻¹, genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹)]
      ![genY, genX⁻¹ ^ 3 * genY⁻¹ * genX ^ 2] :=
    (acEquiv_inv_slot0 _ _ (by group)).trans
      (acEquiv_mul_slot1 _ _ 1 (by group))
  have h2 : ACEquiv ![genY, genX⁻¹ ^ 3 * genY⁻¹ * genX ^ 2] ![genY, genX⁻¹] :=
    acEquiv_mul_slot1 _ _ (genX⁻¹ ^ 2) (by group)
  have h3 : ACEquiv ![genY, genX⁻¹] (trivialPresentation 2) := by
    have ha : ACEquiv ![genY, genX⁻¹] ![genY, genX] :=
      acEquiv_inv_slot1 genY genX⁻¹ (by group)
    have hb := ha.trans (acEquiv_swap_pair genY genX)
    have hTriv : (![genX, genY] : BalancedPresentation 2) = trivialPresentation 2 := by
      funext i; fin_cases i <;> rfl
    rwa [hTriv] at hb
  exact h1.trans (h2.trans h3)

/-- Helper transferring `ACTrivial (millerSchuppP2 k)` to `ACTrivial (millerSchuppP5 k)`. -/
lemma acTrivial_millerSchuppP5_of_p2 {k : ℤ} (h : ACTrivial (millerSchuppP2 k)) :
    ACTrivial (millerSchuppP5 k) := by
  have hIY : ACEquiv (millerSchuppP5 k) (applyAut autInvertY (millerSchuppP2 k)) :=
    millerSchuppP5_acEquiv_invertY_p2 k
  have hTriv : ACEquiv (applyAut autInvertY (millerSchuppP2 k))
      (applyAut autInvertY (trivialPresentation 2)) :=
    acEquiv_applyAut autInvertY h
  have hFix : ACEquiv (applyAut autInvertY (trivialPresentation 2)) (trivialPresentation 2) := by
    have hEq : applyAut autInvertY (trivialPresentation 2) = ![genX, genY⁻¹] := by
      funext i; fin_cases i
      · change autInvertY genX = genX; simp
      · change autInvertY genY = genY⁻¹; simp
    rw [hEq]
    have ha : ACEquiv ![genX, genY⁻¹] ![genX, genY] :=
      acEquiv_inv_slot1 genX genY⁻¹ (by group)
    have hT : (![genX, genY] : BalancedPresentation 2) = trivialPresentation 2 := by
      funext i; fin_cases i <;> rfl
    rwa [hT] at ha
  exact hIY.trans (hTriv.trans hFix)

/-- At `n = 0`, `millerSchuppP5 0` is Andrews–Curtis trivial. -/
theorem acTrivial_millerSchuppP5_zero : ACTrivial (millerSchuppP5 0) :=
  acTrivial_millerSchuppP5_of_p2 acTrivial_millerSchuppP2_zero

/-- At `n = 1`, `millerSchuppP2 1` is Andrews–Curtis trivial. -/
theorem acTrivial_millerSchuppP2_one : ACTrivial (millerSchuppP2 1) := by
  let r0 := genX⁻¹ * genY * genX * genY⁻¹ ^ 2
  have hStart : millerSchuppP2 1 = ![r0, genX⁻¹ ^ 3 * genY⁻¹ * genX ^ 2 * genY⁻¹] := by
    funext i; fin_cases i
    · change baumslagSolitarRelator 1 = r0
      dsimp only [baumslagSolitarRelator, r0]
      have h12 : (1 : ℤ) + 1 = 2 := rfl
      rw [h12]; simp only [zpow_ofNat]; group
    · change genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹) =
        genX⁻¹ ^ 3 * genY⁻¹ * genX ^ 2 * genY⁻¹
      group
  rw [ACTrivial, hStart]
  have h1 : ACEquiv ![r0, genX⁻¹ ^ 3 * genY⁻¹ * genX ^ 2 * genY⁻¹]
      ![r0, genX⁻¹ ^ 2 * genY⁻¹ ^ 2 * genX * genY⁻¹] :=
    acEquiv_mul_slot1 _ _ (genY * genX⁻¹) (by dsimp only [r0]; group)
  have h2 : ACEquiv ![r0, genX⁻¹ ^ 2 * genY⁻¹ ^ 2 * genX * genY⁻¹]
      ![r0, genX⁻¹ ^ 2 * genY⁻¹ * genX * genY⁻¹ ^ 3] :=
    acEquiv_mul_slot1 _ _ genY (by dsimp only [r0]; group)
  have h3 : ACEquiv ![r0, genX⁻¹ ^ 2 * genY⁻¹ * genX * genY⁻¹ ^ 3]
      ![r0, genX⁻¹ * genY⁻¹ ^ 5] :=
    acEquiv_mul_slot1 _ _ (genY ^ 3) (by dsimp only [r0]; group)
  have h4 : ACEquiv ![r0, genX⁻¹ * genY⁻¹ ^ 5] ![genX⁻¹ * genY⁻¹ ^ 6, genX⁻¹ * genY⁻¹ ^ 5] :=
    acEquiv_mul_slot0 _ _ (genY ^ 2) (by dsimp only [r0]; group)
  have h5a : ACEquiv ![genX⁻¹ * genY⁻¹ ^ 6, genX⁻¹ * genY⁻¹ ^ 5]
      ![genY ^ 6 * genX, genX⁻¹ * genY⁻¹ ^ 5] :=
    acEquiv_inv_slot0 _ _ (by group)
  have h5b : ACEquiv ![genY ^ 6 * genX, genX⁻¹ * genY⁻¹ ^ 5]
      ![genY ^ 6 * genX, genY ^ 5 * genX] :=
    acEquiv_inv_slot1 _ _ (by group)
  have h5c : ACEquiv ![genY ^ 6 * genX, genY ^ 5 * genX] ![genY, genY ^ 5 * genX] :=
    acEquiv_mulInv_slot0 _ _ 1 (by group)
  have h6 : ACEquiv ![genY, genY ^ 5 * genX] (trivialPresentation 2) := by
    have hi1 : ACEquiv ![genY, genY ^ 5 * genX] ![genY, genX⁻¹ * genY⁻¹ ^ 5] :=
      acEquiv_inv_slot1 _ _ (by group)
    have hm1 : ACEquiv ![genY, genX⁻¹ * genY⁻¹ ^ 5] ![genY, genX⁻¹ * genY⁻¹ ^ 4] :=
      acEquiv_mul_slot1 _ _ 1 (by group)
    have hm2 : ACEquiv ![genY, genX⁻¹ * genY⁻¹ ^ 4] ![genY, genX⁻¹ * genY⁻¹ ^ 3] :=
      acEquiv_mul_slot1 _ _ 1 (by group)
    have hm3 : ACEquiv ![genY, genX⁻¹ * genY⁻¹ ^ 3] ![genY, genX⁻¹ * genY⁻¹ ^ 2] :=
      acEquiv_mul_slot1 _ _ 1 (by group)
    have hm4 : ACEquiv ![genY, genX⁻¹ * genY⁻¹ ^ 2] ![genY, genX⁻¹ * genY⁻¹] :=
      acEquiv_mul_slot1 _ _ 1 (by group)
    have hm5 : ACEquiv ![genY, genX⁻¹ * genY⁻¹] ![genY, genX⁻¹] :=
      acEquiv_mul_slot1 _ _ 1 (by group)
    have hi2 : ACEquiv ![genY, genX⁻¹] ![genY, genX] :=
      acEquiv_inv_slot1 _ _ (by group)
    have hb := (hi1.trans (hm1.trans (hm2.trans (hm3.trans (hm4.trans (hm5.trans hi2)))))).trans
      (acEquiv_swap_pair genY genX)
    have hT : (![genX, genY] : BalancedPresentation 2) = trivialPresentation 2 := by
      funext i; fin_cases i <;> rfl
    rwa [hT] at hb
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5a.trans (h5b.trans (h5c.trans h6))))))

/-- At `n = 1`, `millerSchuppP5 1` is Andrews–Curtis trivial. -/
theorem acTrivial_millerSchuppP5_one : ACTrivial (millerSchuppP5 1) :=
  acTrivial_millerSchuppP5_of_p2 acTrivial_millerSchuppP2_one

/-- `σ_x`-reflection duality between negative and non-negative parameters:
`applyAut autInvertX (millerSchuppP2 (-(n + 1))) ~_{AC} millerSchuppP5 n` for every `n : ℤ`. -/
lemma acEquiv_autInvertX_millerSchuppP2_neg (n : ℤ) :
    ACEquiv (applyAut autInvertX (millerSchuppP2 (-(n + 1)))) (millerSchuppP5 n) := by
  let u := autInvertX (baumslagSolitarRelator (-(n + 1)))
  let v := autInvertX (genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹))
  have hL : applyAut autInvertX (millerSchuppP2 (-(n + 1))) = ![u, v] :=
    applyAut_pair autInvertX rfl rfl
  rw [hL]
  have h0b : ACEquiv ![u, v] ![baumslagSolitarRelator n, v] :=
    acEquiv_conj_slot0 u v (genX⁻¹ * genY ^ n) (by
      dsimp only [u, baumslagSolitarRelator]
      have hexp : -(n + 1) + 1 = -n := by omega
      rw [hexp]
      simp only [map_mul, map_inv, map_zpow, autInvertX_genX, autInvertX_genY]
      group)
  have h1a : ACEquiv ![baumslagSolitarRelator n, v] ![baumslagSolitarRelator n, v⁻¹] :=
    acEquiv_inv_slot1 _ v rfl
  have h1b : ACEquiv ![baumslagSolitarRelator n, v⁻¹] (millerSchuppP5 n) :=
    acEquiv_conj_slot1 _ _ genX⁻¹ (by
      dsimp only [v]
      simp only [map_pow, map_mul, map_inv, autInvertX_genX, autInvertX_genY]
      group)
  exact h0b.trans (h1a.trans h1b)

/-- Dual `σ_x`-reflection identity `applyAut autInvertX (millerSchuppP5 (-(n + 1))) ~_{AC} millerSchuppP2 n`. -/
lemma acEquiv_autInvertX_millerSchuppP5_neg (n : ℤ) :
    ACEquiv (applyAut autInvertX (millerSchuppP5 (-(n + 1)))) (millerSchuppP2 n) := by
  have hImg := acEquiv_applyAut autInvertX (acEquiv_autInvertX_millerSchuppP2_neg (-(n + 1)))
  have hInv : autInvertX * autInvertX = 1 := by
    apply mulAut_f2_ext <;> simp
  have hLHS : applyAut autInvertX (applyAut autInvertX (millerSchuppP2 (-( -(n + 1) + 1)))) =
      millerSchuppP2 n := by
    rw [← applyAut_mul, hInv, applyAut_one]
    have hexp : -( -(n + 1) + 1) = n := by omega
    rw [hexp]
  rw [hLHS] at hImg
  exact hImg.symm

/-! ### Section 2: Closed-Form Inductive Ladder for `n = d + 3` (`n ≥ 3`) -/

section NatLadder

private irreducible_def gXY : FreeGroup (Fin 2) := genX * genY

private lemma fold_gXY : genX * genY = gXY := gXY_def.symm
private lemma fold_gXY_assoc (r : FreeGroup (Fin 2)) : genX * (genY * r) = gXY * r := by
  rw [← mul_assoc, fold_gXY]
private lemma fold_gXY_inv : genY⁻¹ * genX⁻¹ = gXY⁻¹ := by
  rw [← fold_gXY, mul_inv_rev]
private lemma fold_gXY_inv_assoc (r : FreeGroup (Fin 2)) : genY⁻¹ * (genX⁻¹ * r) = gXY⁻¹ * r := by
  rw [← mul_assoc, fold_gXY_inv]
private lemma zpow_neg1 (g : FreeGroup (Fin 2)) : g ^ (-1 : ℤ) = g⁻¹ := zpow_neg_one g
private lemma zpow_neg2 (g : FreeGroup (Fin 2)) : g ^ (-2 : ℤ) = g⁻¹ * g⁻¹ := by
  change (g ^ (2 : ℕ))⁻¹ = _; rw [pow_two]; group
private lemma zpow_neg3 (g : FreeGroup (Fin 2)) : g ^ (-3 : ℤ) = g⁻¹ * (g⁻¹ * g⁻¹) := by
  change (g ^ (3 : ℕ))⁻¹ = _; simp only [pow_succ, pow_zero, one_mul]; group
private lemma zpow_neg4 (g : FreeGroup (Fin 2)) : g ^ (-4 : ℤ) = g⁻¹ * (g⁻¹ * (g⁻¹ * g⁻¹)) := by
  change (g ^ (4 : ℕ))⁻¹ = _; simp only [pow_succ, pow_zero, one_mul]; group
private lemma zpow_pos2 (g : FreeGroup (Fin 2)) : g ^ (2 : ℤ) = g * g := by
  change g ^ (2 : ℕ) = _; rw [pow_two]
private lemma zpow_pos3 (g : FreeGroup (Fin 2)) : g ^ (3 : ℤ) = g * (g * g) := by
  change g ^ (3 : ℕ) = _; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
private lemma zpow_pos4 (g : FreeGroup (Fin 2)) : g ^ (4 : ℤ) = g * (g * (g * g)) := by
  change g ^ (4 : ℕ) = _; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
private lemma gXY_zpow_mul_genX (m : ℤ) : gXY ^ m * genX = gXY ^ (m + 1) * genY⁻¹ := by
  have hx : genX = gXY * genY⁻¹ := by rw [gXY_def]; group
  nth_rw 1 [hx]
  rw [← mul_assoc, ← zpow_add_one]
private lemma gXY_zpow_mul_genX_assoc (m : ℤ) (r : FreeGroup (Fin 2)) :
    gXY ^ m * (genX * r) = gXY ^ (m + 1) * (genY⁻¹ * r) := by
  rw [← mul_assoc, gXY_zpow_mul_genX, mul_assoc]

local macro "ac_group" : tactic => `(tactic| (
  try simp only [inv_one, one_mul, mul_one]
  try group
  repeat (first
    | rw [zpow_neg1] | rw [zpow_neg2] | rw [zpow_neg3] | rw [zpow_neg4]
    | rw [zpow_pos2] | rw [zpow_pos3] | rw [zpow_pos4]
    | rw [mul_assoc]
    | rw [fold_gXY_assoc] | rw [fold_gXY]
    | rw [fold_gXY_inv_assoc] | rw [fold_gXY_inv])
  try group
  repeat (first
    | rw [mul_assoc]
    | rw [gXY_zpow_mul_genX_assoc]
    | rw [gXY_zpow_mul_genX])
  try group
  try simp only [gXY_def]
  repeat (first
    | rw [zpow_neg1] | rw [zpow_neg2] | rw [zpow_neg3] | rw [zpow_neg4]
    | rw [zpow_pos2] | rw [zpow_pos3] | rw [zpow_pos4])
  try group))

private def p2AnchorU : FreeGroup (Fin 2) :=
  genX * genX * genX * genY * genX⁻¹ * genX⁻¹ * genY

private def p2MidAnchorU : FreeGroup (Fin 2) :=
  genX * genX * genY * genX * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY

private def p5TransAnchorU : FreeGroup (Fin 2) :=
  (genX * genY) * (genX * genY) * genX * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genY⁻¹

private def bsFlipW (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genY ^ d * genY * genY * genY * genY * genX⁻¹ * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹

private def stLAInitW (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * genX * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * genX⁻¹ * genY ^ d * genY * genY * genY * genX⁻¹ * genY

private def stLBInitW (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * genY ^ d * genY * genY * genY * genX⁻¹ * genY * (genX * genY) ^ d * (genX * genY) * (genX * genY) * (genX * genY)

private def midDiagW (d : ℕ) : FreeGroup (Fin 2) :=
  (genX * genY) ^ d * (genX * genY) * (genX * genY) * (genX * genY) * (genX * genY) * genX⁻¹ * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genX

private def mV1W (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genY * (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * genY

private def mV2W (d : ℕ) : FreeGroup (Fin 2) :=
  (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * genY * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genY⁻¹ * genX * genY * genY

private def mV3W (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * genY * genY * (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * genX⁻¹ * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * genY⁻¹ * genX * genY

private def mV4W (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY * (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genX * genX * genY

private def rTop1W (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * genY * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genY * (genX * genY) ^ d * (genX * genY) * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY

private def stRCInitW (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * genY * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * genY⁻¹ * (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹

private def postRCW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genX * genX * genY * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹

private def stRDInitW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * genY * genX * genX * genY * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹

private def stRDEndW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY⁻¹ * (genX ^ d)⁻¹ * genX⁻¹ * genY * genX * genX * genY * genX * (genY⁻¹ * genX⁻¹) * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹

private def postRDW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genY * genX * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹

private def bsYW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genX * genX * genY⁻¹ * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹ * genY

private def s9aW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹

private def s9bW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * genY * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genY * genX⁻¹ * genY⁻¹

private def s9cW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genY

private def s11aW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY * genY * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genY

private def stREInitW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * (genX * genY) * (genX * genY) * (genX ^ d)⁻¹ * genX⁻¹ * genY⁻¹

private def stREEndW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * (genX * genY) * (genX * genY) * genX⁻¹ * genY⁻¹

private def s11dW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genX * genY⁻¹ * genX⁻¹ * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * genX * genY

private def stRFInitW (d : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY * genX * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * genX * genY

private def stRFEndW (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY ^ d * genY * genX * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * genX * genY

private def s12cW (d : ℕ) : FreeGroup (Fin 2) :=
  genX * genY * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY ^ d * genY * genY * genY * genX⁻¹ * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹

private def stateLA (n a b : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * genX * (genY ^ a)⁻¹ * genX⁻¹ * genY ^ n * genX⁻¹ * genY * (genX * genY) ^ b

private def stateLB (n a b : ℕ) : FreeGroup (Fin 2) :=
  genX * genX * genY ^ a * genX⁻¹ * genY * (genX * genY) ^ n * genX⁻¹ * ((genX * genY) ^ b)⁻¹ * genX

private def stateRC (d a b : ℕ) : FreeGroup (Fin 2) :=
  genX ^ b * genX * genX * genY * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * genY⁻¹ * (genX * genY) ^ a * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹

private def stateRD (d a b : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY⁻¹ * (genX ^ b)⁻¹ * genX⁻¹ * genY * genX * genX * genY * genX * ((genX * genY) ^ a)⁻¹ * (genY⁻¹ * genX⁻¹) * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹

private def stateRE (d a b : ℕ) : FreeGroup (Fin 2) :=
  genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * (genY ^ b)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * (genX * genY) * (genX * genY) * (genX ^ a)⁻¹ * genX⁻¹ * genY⁻¹

private def stateRF (d a b : ℕ) : FreeGroup (Fin 2) :=
  genX ^ a * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY ^ b * genY * genX * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * genX * genY

private lemma loop_LA (n : ℕ) :
    ∀ (a b : ℕ), ACEquiv ![p2AnchorU, stateLA n a b] ![p2AnchorU, stateLA n 0 (a + b)]
  | 0, b => by simp only [Nat.zero_add]; exact ACEquiv.refl _
  | a + 1, b => by
    let C : FreeGroup (Fin 2) := genX * genX * genX * genY⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹
    let cp : FreeGroup (Fin 2) := genY⁻¹ * genX⁻¹ * ((genX * genY) ^ b)⁻¹ * (genY⁻¹ * genX⁻¹) * genX * genX * (genY ^ n)⁻¹ * genX * genY ^ a * genY * genX⁻¹ * genX⁻¹ * genX⁻¹
    have hMul : ACEquiv ![p2AnchorU, stateLA n (a + 1) b]
        ![p2AnchorU, stateLA n (a + 1) b * (C * p2AnchorU * C⁻¹)] :=
      acEquiv_mul_slot1 _ _ C rfl
    have hConj : ACEquiv ![p2AnchorU, stateLA n (a + 1) b * (C * p2AnchorU * C⁻¹)]
        ![p2AnchorU, stateLA n a (b + 1)] :=
      acEquiv_conj_slot1 _ _ cp (by
        dsimp only [p2AnchorU, stateLA, C, cp]
        repeat rw [pow_succ]
        ac_group)
    have hIdx : a + (b + 1) = a + 1 + b := by omega
    exact hMul.trans (hConj.trans (hIdx ▸ loop_LA n a (b + 1)))

private lemma loop_LB (n : ℕ) :
    ∀ (a b : ℕ), ACEquiv ![p2AnchorU, stateLB n a b] ![p2AnchorU, stateLB n 0 (a + b)]
  | 0, b => by simp only [Nat.zero_add]; exact ACEquiv.refl _
  | a + 1, b => by
    let C : FreeGroup (Fin 2) := genX * genX * genY * genX⁻¹ * genX⁻¹ * genY
    let cp : FreeGroup (Fin 2) := genX⁻¹ * (genX * genY) ^ b * (genX * genY) * genX * ((genX * genY) ^ n)⁻¹ * genY⁻¹ * genX * (genY ^ a)⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹
    have hMul : ACEquiv ![p2AnchorU, stateLB n (a + 1) b]
        ![p2AnchorU, stateLB n (a + 1) b * (C * p2AnchorU⁻¹ * C⁻¹)] :=
      acEquiv_mulInv_slot1 _ _ C rfl
    have hConj : ACEquiv ![p2AnchorU, stateLB n (a + 1) b * (C * p2AnchorU⁻¹ * C⁻¹)]
        ![p2AnchorU, stateLB n a (b + 1)] :=
      acEquiv_conj_slot1 _ _ cp (by
        dsimp only [p2AnchorU, stateLB, C, cp]
        repeat rw [pow_succ]
        ac_group)
    have hIdx : a + (b + 1) = a + 1 + b := by omega
    exact hMul.trans (hConj.trans (hIdx ▸ loop_LB n a (b + 1)))

private lemma loop_RC (d : ℕ) :
    ∀ (a b : ℕ), ACEquiv ![p2MidAnchorU, stateRC d a b] ![p2MidAnchorU, stateRC d 0 (a + b)]
  | 0, b => by simp only [Nat.zero_add]; exact ACEquiv.refl _
  | a + 1, b => by
    let C : FreeGroup (Fin 2) := genX⁻¹ * genY
    let cp : FreeGroup (Fin 2) := genX
    have hMul : ACEquiv ![p2MidAnchorU, stateRC d (a + 1) b]
        ![p2MidAnchorU, stateRC d (a + 1) b * (C * p2MidAnchorU⁻¹ * C⁻¹)] :=
      acEquiv_mulInv_slot1 _ _ C rfl
    have hConj : ACEquiv ![p2MidAnchorU, stateRC d (a + 1) b * (C * p2MidAnchorU⁻¹ * C⁻¹)]
        ![p2MidAnchorU, stateRC d a (b + 1)] :=
      acEquiv_conj_slot1 _ _ cp (by
        dsimp only [p2MidAnchorU, stateRC, C, cp]
        repeat rw [pow_succ]
        ac_group)
    have hIdx : a + (b + 1) = a + 1 + b := by omega
    exact hMul.trans (hConj.trans (hIdx ▸ loop_RC d a (b + 1)))

private lemma loop_RD (d : ℕ) :
    ∀ (a b : ℕ), ACEquiv ![p2MidAnchorU, stateRD d a b] ![p2MidAnchorU, stateRD d 0 (a + b)]
  | 0, b => by simp only [Nat.zero_add]; exact ACEquiv.refl _
  | a + 1, b => by
    let C : FreeGroup (Fin 2) := genX ^ d * genX * genX * genY⁻¹ * (genX ^ b)⁻¹ * genX⁻¹ * genY * genX * genX * genY * genX * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹
    let cp : FreeGroup (Fin 2) := genY * genX * genX * genY * (genX * genY) ^ a * (genX * genY) * (genX * genY) * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX ^ b * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹
    have hMul : ACEquiv ![p2MidAnchorU, stateRD d (a + 1) b]
        ![p2MidAnchorU, stateRD d (a + 1) b * (C * p2MidAnchorU * C⁻¹)] :=
      acEquiv_mul_slot1 _ _ C rfl
    have hConj : ACEquiv ![p2MidAnchorU, stateRD d (a + 1) b * (C * p2MidAnchorU * C⁻¹)]
        ![p2MidAnchorU, stateRD d a (b + 1)] :=
      acEquiv_conj_slot1 _ _ cp (by
        dsimp only [p2MidAnchorU, stateRD, C, cp]
        repeat rw [pow_succ]
        ac_group)
    have hIdx : a + (b + 1) = a + 1 + b := by omega
    exact hMul.trans (hConj.trans (hIdx ▸ loop_RD d a (b + 1)))

private lemma loop_RE (d : ℕ) :
    ∀ (a b : ℕ), ACEquiv ![p5TransAnchorU, stateRE d a b] ![p5TransAnchorU, stateRE d 0 (a + b)]
  | 0, b => by simp only [Nat.zero_add]; exact ACEquiv.refl _
  | a + 1, b => by
    let C : FreeGroup (Fin 2) := genY * genX ^ a * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹
    let cp : FreeGroup (Fin 2) := 1
    have hMul : ACEquiv ![p5TransAnchorU, stateRE d (a + 1) b]
        ![p5TransAnchorU, stateRE d (a + 1) b * (C * p5TransAnchorU * C⁻¹)] :=
      acEquiv_mul_slot1 _ _ C rfl
    have hConj : ACEquiv ![p5TransAnchorU, stateRE d (a + 1) b * (C * p5TransAnchorU * C⁻¹)]
        ![p5TransAnchorU, stateRE d a (b + 1)] :=
      acEquiv_conj_slot1 _ _ cp (by
        dsimp only [p5TransAnchorU, stateRE, C, cp]
        repeat rw [pow_succ]
        ac_group)
    have hIdx : a + (b + 1) = a + 1 + b := by omega
    exact hMul.trans (hConj.trans (hIdx ▸ loop_RE d a (b + 1)))

private lemma loop_RF (d : ℕ) :
    ∀ (a b : ℕ), ACEquiv ![p5TransAnchorU, stateRF d a b] ![p5TransAnchorU, stateRF d 0 (a + b)]
  | 0, b => by simp only [Nat.zero_add]; exact ACEquiv.refl _
  | a + 1, b => by
    let C : FreeGroup (Fin 2) := genX ^ a * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹
    let cp : FreeGroup (Fin 2) := genX ^ a * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY * genX * genY * genX * genY * (genX ^ a)⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹
    have hMul : ACEquiv ![p5TransAnchorU, stateRF d (a + 1) b]
        ![p5TransAnchorU, stateRF d (a + 1) b * (C * p5TransAnchorU⁻¹ * C⁻¹)] :=
      acEquiv_mulInv_slot1 _ _ C rfl
    have hConj : ACEquiv ![p5TransAnchorU, stateRF d (a + 1) b * (C * p5TransAnchorU⁻¹ * C⁻¹)]
        ![p5TransAnchorU, stateRF d a (b + 1)] :=
      acEquiv_conj_slot1 _ _ cp (by
        dsimp only [p5TransAnchorU, stateRF, C, cp]
        repeat rw [pow_succ]
        ac_group)
    have hIdx : a + (b + 1) = a + 1 + b := by omega
    exact hMul.trans (hConj.trans (hIdx ▸ loop_RF d a (b + 1)))

private lemma step_L1 (d : ℕ) :
    ACEquiv ![p2AnchorU, bsFlipW d] ![p2AnchorU, stLAInitW d] := by
  let C : FreeGroup (Fin 2) := genX * genY ^ d * genY * genY * genY * genY * genX⁻¹ * genX⁻¹ * genY
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX * genX * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * genX⁻¹
  have hEq : cp * ((bsFlipW d * (C * (p2AnchorU)⁻¹ * C⁻¹))⁻¹) * cp⁻¹ = stLAInitW d := by
    dsimp only [C, bsFlipW, cp, p2AnchorU, stLAInitW]
    ac_group
  exact ((acEquiv_mulInv_slot1 _ _ C rfl).trans (acEquiv_inv_slot1 _ _ rfl)).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_M1 (d : ℕ) :
    ACEquiv ![p2AnchorU, midDiagW d] ![midDiagW d, mV1W d] := by
  let C : FreeGroup (Fin 2) := genX * genX * genX * genY * genX⁻¹ * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genX
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX * genX * genY⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (p2AnchorU * (C * (midDiagW d)⁻¹ * C⁻¹)) * cp⁻¹ = mV1W d := by
    dsimp only [C, cp, mV1W, midDiagW, p2AnchorU]
    ac_group
  exact ((acEquiv_mulInv_slot0 _ _ C rfl).trans (acEquiv_conj_slot0 _ _ cp hEq)).trans (acEquiv_swap_pair (mV1W d) (midDiagW d))

private lemma step_M2 (d : ℕ) :
    ACEquiv ![midDiagW d, mV1W d] ![midDiagW d, mV2W d] := by
  let C : FreeGroup (Fin 2) := genX * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹)
  let cp : FreeGroup (Fin 2) := genY⁻¹ * (genX * genY) ^ d * (genX * genY) * (genX * genY) * (genX * genY) * genX⁻¹ * genX⁻¹
  have hEq : cp * (mV1W d * (C * (midDiagW d) * C⁻¹)) * cp⁻¹ = mV2W d := by
    dsimp only [C, cp, mV1W, mV2W, midDiagW]
    ac_group
  exact (acEquiv_mul_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_M3 (d : ℕ) :
    ACEquiv ![midDiagW d, mV2W d] ![midDiagW d, mV3W d] := by
  let C : FreeGroup (Fin 2) := (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * genY * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹)
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX⁻¹ * genY * (genX * genY) ^ d * (genX * genY) * genX * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genY⁻¹ * genY⁻¹ * genX⁻¹ * genY * (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * genY⁻¹ * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹)
  have hEq : cp * (mV2W d * (C * (midDiagW d) * C⁻¹)) * cp⁻¹ = mV3W d := by
    dsimp only [C, cp, mV2W, mV3W, midDiagW]
    ac_group
  exact (acEquiv_mul_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_M4 (d : ℕ) :
    ACEquiv ![midDiagW d, mV3W d] ![midDiagW d, mV4W d] := by
  let C : FreeGroup (Fin 2) := genX * genX * genY * genY * (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genX
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX⁻¹ * genY * (genX * genY) ^ d * (genX * genY) * genX * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genY⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (mV3W d * (C * (midDiagW d)⁻¹ * C⁻¹)) * cp⁻¹ = mV4W d := by
    dsimp only [C, cp, mV3W, mV4W, midDiagW]
    ac_group
  exact (acEquiv_mulInv_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_M5 (d : ℕ) :
    ACEquiv ![midDiagW d, mV4W d] ![p2MidAnchorU, midDiagW d] := by
  let C : FreeGroup (Fin 2) := genX * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY * (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genX
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX * genY * genX * genX * genY * genX * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * genY⁻¹ * genX * genY * genX * genY⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (mV4W d * (C * (midDiagW d)⁻¹ * C⁻¹)) * cp⁻¹ = p2MidAnchorU := by
    dsimp only [C, cp, mV4W, midDiagW, p2MidAnchorU]
    ac_group
  exact ((acEquiv_mulInv_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)).trans (acEquiv_swap_pair (midDiagW d) (p2MidAnchorU))

private lemma step_RT1 (d : ℕ) :
    ACEquiv ![p2MidAnchorU, midDiagW d] ![p2MidAnchorU, rTop1W d] := by
  let C : FreeGroup (Fin 2) := (genX * genY) ^ d * (genX * genY) * (genX * genY) * (genX * genY) * (genX * genY) * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX * genY * genX * genX * genY * genX * ((genX * genY) ^ d)⁻¹ * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹) * (genY⁻¹ * genX⁻¹)
  have hEq : cp * ((midDiagW d * (C * (p2MidAnchorU)⁻¹ * C⁻¹))⁻¹) * cp⁻¹ = rTop1W d := by
    dsimp only [C, cp, midDiagW, p2MidAnchorU, rTop1W]
    ac_group
  exact ((acEquiv_mulInv_slot1 _ _ C rfl).trans (acEquiv_inv_slot1 _ _ rfl)).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_RT2 (d : ℕ) :
    ACEquiv ![p2MidAnchorU, rTop1W d] ![p2MidAnchorU, stRCInitW d] := by
  let C : FreeGroup (Fin 2) := genX * genX * genY * genX * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹
  let cp : FreeGroup (Fin 2) := genY * genX * genX * genY * genX * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * ((rTop1W d * (C * (p2MidAnchorU) * C⁻¹))⁻¹) * cp⁻¹ = stRCInitW d := by
    dsimp only [C, cp, p2MidAnchorU, rTop1W, stRCInitW]
    ac_group
  exact ((acEquiv_mul_slot1 _ _ C rfl).trans (acEquiv_inv_slot1 _ _ rfl)).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_RD0 (d : ℕ) :
    ACEquiv ![p2MidAnchorU, postRCW d] ![p2MidAnchorU, stRDInitW d] := by
  let C : FreeGroup (Fin 2) := genX ^ d * genX * genX * genX * genX * genY * genX * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹
  let cp : FreeGroup (Fin 2) := genY * genX * genX * genY * (genX * genY) ^ d * (genX * genY) * (genX * genY) * genX⁻¹ * genY⁻¹ * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (postRCW d * (C * (p2MidAnchorU) * C⁻¹)) * cp⁻¹ = stRDInitW d := by
    dsimp only [C, cp, p2MidAnchorU, postRCW, stRDInitW]
    ac_group
  exact (acEquiv_mul_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_RD_end (d : ℕ) :
    ACEquiv ![p2MidAnchorU, stRDEndW d] ![p2MidAnchorU, postRDW d] := by
  let C : FreeGroup (Fin 2) := genX ^ d * genX * genX * genY⁻¹ * (genX ^ d)⁻¹ * genX⁻¹ * genY * genX * genX * genY * genX * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹
  let cp : FreeGroup (Fin 2) := genY * genX * genX * genY * genX * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX ^ d * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * ((stRDEndW d * (C * (p2MidAnchorU) * C⁻¹))⁻¹) * cp⁻¹ = postRDW d := by
    dsimp only [C, cp, p2MidAnchorU, postRDW, stRDEndW]
    ac_group
  exact ((acEquiv_mul_slot1 _ _ C rfl).trans (acEquiv_inv_slot1 _ _ rfl)).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_S8 (d : ℕ) :
    ACEquiv ![p2MidAnchorU, postRDW d] ![bsYW d, postRDW d] := by
  let C : FreeGroup (Fin 2) := genX * genX * genY * genX * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX * genY * genX * genX * genY * genX * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (p2MidAnchorU * (C * (postRDW d)⁻¹ * C⁻¹)) * cp⁻¹ = bsYW d := by
    dsimp only [C, bsYW, cp, p2MidAnchorU, postRDW]
    ac_group
  exact (acEquiv_mulInv_slot0 _ _ C rfl).trans (acEquiv_conj_slot0 _ _ cp hEq)

private lemma step_S9a (d : ℕ) :
    ACEquiv ![bsYW d, postRDW d] ![bsYW d, s9aW d] := by
  let C : FreeGroup (Fin 2) := genX ^ d * genX * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genY
  let cp : FreeGroup (Fin 2) := genY * genX * genX * genY * genX * genY⁻¹ * genX⁻¹ * genX⁻¹ * genY⁻¹ * genX ^ d * genX * genX * genY⁻¹ * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (postRDW d * (C * (bsYW d)⁻¹ * C⁻¹)) * cp⁻¹ = s9aW d := by
    dsimp only [C, bsYW, cp, postRDW, s9aW]
    ac_group
  exact (acEquiv_mulInv_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_S9b (d : ℕ) :
    ACEquiv ![bsYW d, s9aW d] ![bsYW d, s9bW d] := by
  let C : FreeGroup (Fin 2) := genX ^ d * genX * genX * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹
  let cp : FreeGroup (Fin 2) := genY * genX * genY⁻¹ * genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (s9aW d * (C * (bsYW d) * C⁻¹)) * cp⁻¹ = s9bW d := by
    dsimp only [C, bsYW, cp, s9aW, s9bW]
    ac_group
  exact (acEquiv_mul_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_S9c (d : ℕ) :
    ACEquiv ![bsYW d, s9bW d] ![bsYW d, s9cW d] := by
  let C : FreeGroup (Fin 2) := genX ^ d * genX * genX * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (s9bW d * (C * (bsYW d) * C⁻¹)) * cp⁻¹ = s9cW d := by
    dsimp only [C, bsYW, cp, s9bW, s9cW]
    ac_group
  exact (acEquiv_mul_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_S10 (d : ℕ) :
    ACEquiv ![bsYW d, s9cW d] ![p5TransAnchorU, s9cW d] := by
  let C : FreeGroup (Fin 2) := 1
  let cp : FreeGroup (Fin 2) := genY * (genX * genY) * (genX * genY) * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (bsYW d * (C * (s9cW d)⁻¹ * C⁻¹)) * cp⁻¹ = p5TransAnchorU := by
    dsimp only [C, bsYW, cp, p5TransAnchorU, s9cW]
    ac_group
  exact (acEquiv_mulInv_slot0 _ _ C rfl).trans (acEquiv_conj_slot0 _ _ cp hEq)

private lemma step_S11a (d : ℕ) :
    ACEquiv ![p5TransAnchorU, s9cW d] ![p5TransAnchorU, s11aW d] := by
  let C : FreeGroup (Fin 2) := genX ^ d * genX * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX * genY * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (s9cW d * (C * (p5TransAnchorU)⁻¹ * C⁻¹)) * cp⁻¹ = s11aW d := by
    dsimp only [C, cp, p5TransAnchorU, s11aW, s9cW]
    ac_group
  exact (acEquiv_mulInv_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_S11b (d : ℕ) :
    ACEquiv ![p5TransAnchorU, s11aW d] ![p5TransAnchorU, stREInitW d] := by
  let C : FreeGroup (Fin 2) := genX ^ d * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹
  let cp : FreeGroup (Fin 2) := genY * genX ^ d * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY * genX * genY * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * ((s11aW d * (C * (p5TransAnchorU)⁻¹ * C⁻¹))⁻¹) * cp⁻¹ = stREInitW d := by
    dsimp only [C, cp, p5TransAnchorU, s11aW, stREInitW]
    ac_group
  exact ((acEquiv_mulInv_slot1 _ _ C rfl).trans (acEquiv_inv_slot1 _ _ rfl)).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_S11d (d : ℕ) :
    ACEquiv ![p5TransAnchorU, stREEndW d] ![p5TransAnchorU, s11dW d] := by
  let C : FreeGroup (Fin 2) := genX⁻¹ * genY⁻¹ * genX⁻¹
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX⁻¹ * genY ^ d * genY * genY * genY * genY * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (stREEndW d * (C * (p5TransAnchorU) * C⁻¹)) * cp⁻¹ = s11dW d := by
    dsimp only [C, cp, p5TransAnchorU, s11dW, stREEndW]
    ac_group
  exact (acEquiv_mul_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_S12a (d : ℕ) :
    ACEquiv ![p5TransAnchorU, s11dW d] ![p5TransAnchorU, stRFInitW d] := by
  let C : FreeGroup (Fin 2) := genX ^ d * genX * genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹
  let cp : FreeGroup (Fin 2) := genY⁻¹ * genX⁻¹ * genY ^ d * genY * genY * genY * genY * genX * genY * (genX ^ d)⁻¹ * genX⁻¹ * genX⁻¹ * genX⁻¹
  have hEq : cp * (s11dW d * (C * (p5TransAnchorU)⁻¹ * C⁻¹)) * cp⁻¹ = stRFInitW d := by
    dsimp only [C, cp, p5TransAnchorU, s11dW, stRFInitW]
    ac_group
  exact (acEquiv_mulInv_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_S12c (d : ℕ) :
    ACEquiv ![p5TransAnchorU, stRFEndW d] ![p5TransAnchorU, s12cW d] := by
  let C : FreeGroup (Fin 2) := genX * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹
  let cp : FreeGroup (Fin 2) := genY * genX * genY * genX * genY * genX⁻¹ * genX⁻¹
  have hEq : cp * ((stRFEndW d * (C * (p5TransAnchorU)⁻¹ * C⁻¹))⁻¹) * cp⁻¹ = s12cW d := by
    dsimp only [C, cp, p5TransAnchorU, s12cW, stRFEndW]
    ac_group
  exact ((acEquiv_mulInv_slot1 _ _ C rfl).trans (acEquiv_inv_slot1 _ _ rfl)).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma step_S12d (d : ℕ) :
    ACEquiv ![p5TransAnchorU, s12cW d] ![p5TransAnchorU, bsFlipW d] := by
  let C : FreeGroup (Fin 2) := genX * genY * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹
  let cp : FreeGroup (Fin 2) := genY ^ d * genY * genY * genY * genX * (genY ^ d)⁻¹ * genY⁻¹ * genY⁻¹ * genY⁻¹ * genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹
  have hEq : cp * (s12cW d * (C * (p5TransAnchorU) * C⁻¹)) * cp⁻¹ = bsFlipW d := by
    dsimp only [C, bsFlipW, cp, p5TransAnchorU, s12cW]
    ac_group
  exact (acEquiv_mul_slot1 _ _ C rfl).trans (acEquiv_conj_slot1 _ _ cp hEq)

private lemma bridge_LA (d : ℕ) :
    ACEquiv ![p2AnchorU, stLAInitW d] ![p2AnchorU, stLBInitW d] := by
  have hStart : stLAInitW d = stateLA (d + 3) (d + 3) 0 := by
    dsimp only [stLAInitW, stateLA]; repeat rw [pow_zero]; repeat rw [pow_succ]; ac_group
  have hEnd : stateLA (d + 3) 0 ((d + 3) + 0) = stLBInitW d := by
    dsimp only [stateLA, stLBInitW]; rw [Nat.add_zero]; repeat rw [pow_zero]; repeat rw [pow_succ]; ac_group
  rw [hStart, ← hEnd]
  exact loop_LA (d + 3) (d + 3) 0

private lemma bridge_LB (d : ℕ) :
    ACEquiv ![p2AnchorU, stLBInitW d] ![p2AnchorU, midDiagW d] := by
  have hStart : stLBInitW d = stateLB (d + 3) (d + 3) 0 := by
    dsimp only [stLBInitW, stateLB]; repeat rw [pow_zero]; repeat rw [pow_succ]; ac_group
  have hEnd : stateLB (d + 3) 0 ((d + 3) + 0) = midDiagW d := by
    dsimp only [stateLB, midDiagW]; rw [Nat.add_zero]; repeat rw [pow_zero]; repeat rw [pow_succ]; ac_group
  rw [hStart, ← hEnd]
  exact loop_LB (d + 3) (d + 3) 0

private lemma bridge_RC (d : ℕ) :
    ACEquiv ![p2MidAnchorU, stRCInitW d] ![p2MidAnchorU, postRCW d] := by
  have hStart : stRCInitW d = stateRC d (d + 2) 0 := by
    dsimp only [stRCInitW, stateRC]; repeat rw [pow_zero]; repeat rw [pow_succ]; ac_group
  have hEnd : stateRC d 0 ((d + 2) + 0) = postRCW d := by
    dsimp only [stateRC, postRCW]; rw [Nat.add_zero]; repeat rw [pow_zero]; repeat rw [pow_succ]; ac_group
  rw [hStart, ← hEnd]
  exact loop_RC d (d + 2) 0

private lemma bridge_RD (d : ℕ) :
    ACEquiv ![p2MidAnchorU, stRDInitW d] ![p2MidAnchorU, stRDEndW d] := by
  have hStart : stRDInitW d = stateRD d d 0 := by
    dsimp only [stRDInitW, stateRD]
    simp only [pow_zero, inv_one, mul_one]
  have hEnd : stateRD d 0 (d + 0) = stRDEndW d := by
    dsimp only [stateRD, stRDEndW]
    rw [Nat.add_zero]
    simp only [pow_zero, inv_one, mul_one]
  rw [hStart, ← hEnd]
  exact loop_RD d d 0

private lemma bridge_RE (d : ℕ) :
    ACEquiv ![p5TransAnchorU, stREInitW d] ![p5TransAnchorU, stREEndW d] := by
  have hStart : stREInitW d = stateRE d d 0 := by
    dsimp only [stREInitW, stateRE]
    simp only [pow_zero, inv_one, mul_one]
  have hEnd : stateRE d 0 (d + 0) = stREEndW d := by
    dsimp only [stateRE, stREEndW]
    rw [Nat.add_zero]
    simp only [pow_zero, inv_one, mul_one]
  rw [hStart, ← hEnd]
  exact loop_RE d d 0

private lemma bridge_RF (d : ℕ) :
    ACEquiv ![p5TransAnchorU, stRFInitW d] ![p5TransAnchorU, stRFEndW d] := by
  have hStart : stRFInitW d = stateRF d d 0 := by
    dsimp only [stRFInitW, stateRF]
    simp only [pow_zero, mul_one]
  have hEnd : stateRF d 0 (d + 0) = stRFEndW d := by
    dsimp only [stateRF, stRFEndW]
    rw [Nat.add_zero]
    simp only [pow_zero, one_mul]
  rw [hStart, ← hEnd]
  exact loop_RF d d 0

/-- Closed-form equivalence `millerSchuppP2 (d + 3) ~_{AC} millerSchuppP5 (d + 3)` for all `d : ℕ`. -/
theorem millerSchuppP2_acEquiv_millerSchuppP5_nat_add_three (d : ℕ) :
    ACEquiv (millerSchuppP2 ((d : ℤ) + 3)) (millerSchuppP5 ((d : ℤ) + 3)) := by
  have h0 : ACEquiv (millerSchuppP2 ((d : ℤ) + 3)) ![p2AnchorU, bsFlipW d] := by
    let r0 := genX⁻¹ * genY ^ (d + 3) * genX * (genY ^ (d + 4))⁻¹
    let r1 := genX⁻¹ ^ 3 * genY⁻¹ * genX ^ 2 * genY⁻¹
    have hInit : millerSchuppP2 ((d : ℤ) + 3) = ![r0, r1] := by
      funext i; fin_cases i
      · change baumslagSolitarRelator ((d : ℤ) + 3) = r0
        dsimp only [baumslagSolitarRelator, r0]
        have he1 : ((d : ℤ) + 3) = ((d + 3 : ℕ) : ℤ) := by omega
        have he2 : ((d : ℤ) + 3) + 1 = ((d + 4 : ℕ) : ℤ) := by omega
        rw [he2, he1]; simp only [zpow_natCast]
      · change genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹) = r1
        dsimp only [r1]; group
    rw [hInit]
    have ha : ACEquiv ![r0, r1] ![r0⁻¹, r1] := acEquiv_inv_slot0 r0 r1 rfl
    have hb : ACEquiv ![r0⁻¹, r1] ![bsFlipW d, r1] :=
      acEquiv_conj_slot0 _ r1 genX (by
        dsimp only [r0, bsFlipW]; repeat rw [pow_succ]; group)
    have hc : ACEquiv ![bsFlipW d, r1] ![bsFlipW d, r1⁻¹] := acEquiv_inv_slot1 _ r1 rfl
    have hd : ACEquiv ![bsFlipW d, r1⁻¹] ![bsFlipW d, p2AnchorU] :=
      acEquiv_conj_slot1 _ _ (genX ^ 3) (by dsimp only [r1, p2AnchorU]; ac_group)
    exact ha.trans (hb.trans (hc.trans (hd.trans (acEquiv_swap_pair (bsFlipW d) p2AnchorU))))
  have hEnd : ACEquiv ![p5TransAnchorU, bsFlipW d] (millerSchuppP5 ((d : ℤ) + 3)) := by
    have ha := acEquiv_swap_pair p5TransAnchorU (bsFlipW d)
    have hb : ACEquiv ![bsFlipW d, p5TransAnchorU] ![(bsFlipW d)⁻¹, p5TransAnchorU] :=
      acEquiv_inv_slot0 (bsFlipW d) p5TransAnchorU rfl
    have hc : ACEquiv ![(bsFlipW d)⁻¹, p5TransAnchorU]
        ![baumslagSolitarRelator ((d : ℤ) + 3), p5TransAnchorU] :=
      acEquiv_conj_slot0 _ _ genX⁻¹ (by
        dsimp only [bsFlipW, baumslagSolitarRelator]
        have he1 : ((d : ℤ) + 3) = ((d + 3 : ℕ) : ℤ) := by omega
        have he2 : ((d : ℤ) + 3) + 1 = ((d + 4 : ℕ) : ℤ) := by omega
        rw [he2, he1]; simp only [zpow_natCast]; repeat rw [pow_succ]; ac_group)
    let w5 := genX⁻¹ * (genY * genX ^ 2 * genY * genX⁻¹ ^ 2)
    have hd0 : ACEquiv ![baumslagSolitarRelator ((d : ℤ) + 3), p5TransAnchorU]
        ![baumslagSolitarRelator ((d : ℤ) + 3), p5TransAnchorU⁻¹] :=
      acEquiv_inv_slot1 _ p5TransAnchorU rfl
    have hd : ACEquiv ![baumslagSolitarRelator ((d : ℤ) + 3), p5TransAnchorU⁻¹]
        ![baumslagSolitarRelator ((d : ℤ) + 3), autTransvectionX w5] :=
      acEquiv_conj_slot1 _ _ (genY⁻¹ * genX⁻¹) (by
        dsimp only [p5TransAnchorU, w5]
        rw [pow_two, pow_two]
        simp only [map_mul, map_inv, autTransvectionX_genX, autTransvectionX_genY]
        group)
    have he : ACEquiv ![baumslagSolitarRelator ((d : ℤ) + 3), autTransvectionX w5]
        (millerSchuppP5 ((d : ℤ) + 3)) := by
      have h0conj : ACEquiv ![baumslagSolitarRelator ((d : ℤ) + 3), autTransvectionX w5]
          (applyAut autTransvectionX (millerSchuppP5 ((d : ℤ) + 3))) := by
        have hTarget : applyAut autTransvectionX (millerSchuppP5 ((d : ℤ) + 3)) =
            ![autTransvectionX (baumslagSolitarRelator ((d : ℤ) + 3)), autTransvectionX w5] :=
          applyAut_pair autTransvectionX rfl rfl
        rw [hTarget]
        exact acEquiv_conj_slot0 _ _ genY⁻¹ (by
          dsimp only [baumslagSolitarRelator]
          simp only [map_mul, map_inv, map_zpow, autTransvectionX_genX, autTransvectionX_genY]
          group)
      exact h0conj.trans (acEquiv_autTransvectionX_baumslagSolitar ((d : ℤ) + 3) w5)
    exact ha.trans (hb.trans (hc.trans (hd0.trans (hd.trans he))))
  exact h0.trans ((step_L1 d).trans ((bridge_LA d).trans ((bridge_LB d).trans
    ((step_M1 d).trans ((step_M2 d).trans ((step_M3 d).trans ((step_M4 d).trans
    ((step_M5 d).trans ((step_RT1 d).trans ((step_RT2 d).trans ((bridge_RC d).trans
    ((step_RD0 d).trans ((bridge_RD d).trans ((step_RD_end d).trans ((step_S8 d).trans
    ((step_S9a d).trans ((step_S9b d).trans ((step_S9c d).trans ((step_S10 d).trans
    ((step_S11a d).trans ((step_S11b d).trans ((bridge_RE d).trans ((step_S11d d).trans
    ((step_S12a d).trans ((bridge_RF d).trans ((step_S12c d).trans ((step_S12d d).trans
      hEnd)))))))))))))))))))))))))))

end NatLadder

/-! ### Section 3: Parametric `P₂(n) ~_{AC} P₅(n)` Equivalence (`∀ n : ℤ`) and Four New Benchmark Collapses -/

/-- Equivalence `millerSchuppP2 (m : ℤ) ~_{AC} millerSchuppP5 (m : ℤ)` for all `m : ℕ`. -/
lemma millerSchuppP2_acEquiv_millerSchuppP5_nat :
    ∀ m : ℕ, ACEquiv (millerSchuppP2 (m : ℤ)) (millerSchuppP5 (m : ℤ))
  | 0 => acTrivial_millerSchuppP2_zero.trans acTrivial_millerSchuppP5_zero.symm
  | 1 => acTrivial_millerSchuppP2_one.trans acTrivial_millerSchuppP5_one.symm
  | 2 => millerSchuppP2_two_acEquiv_millerSchuppP5_two
  | d + 3 => millerSchuppP2_acEquiv_millerSchuppP5_nat_add_three d

/-- **Theorem 5a (Universal Parametric `P₂(n) ~_{AC} P₅(n)` Equivalence for Every Integer `n : ℤ`)**:
For every integer `n : ℤ`, `MS(n, x⁻² y⁻¹ x² y⁻¹)` is Andrews–Curtis equivalent to
`MS(n, y x² y x⁻²)`. -/
theorem millerSchuppP2_acEquiv_millerSchuppP5 (n : ℤ) :
    ACEquiv (millerSchuppP2 n) (millerSchuppP5 n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    exact millerSchuppP2_acEquiv_millerSchuppP5_nat m
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -(n + 1) = (m : ℤ) := ⟨(-(n + 1)).toNat, by omega⟩
    have hn_eq : n = -((m : ℤ) + 1) := by omega
    rw [hn_eq]
    have hPos : ACEquiv (millerSchuppP5 (m : ℤ)) (millerSchuppP2 (m : ℤ)) :=
      (millerSchuppP2_acEquiv_millerSchuppP5_nat m).symm
    have hL : ACEquiv (millerSchuppP2 (-((m : ℤ) + 1)))
        (applyAut autInvertX (millerSchuppP5 (m : ℤ))) := by
      have hImg := acEquiv_applyAut autInvertX (acEquiv_autInvertX_millerSchuppP2_neg (m : ℤ))
      have hInv : autInvertX * autInvertX = 1 := by apply mulAut_f2_ext <;> simp
      rwa [← applyAut_mul, hInv, applyAut_one] at hImg
    have hR : ACEquiv (applyAut autInvertX (millerSchuppP2 (m : ℤ)))
        (millerSchuppP5 (-((m : ℤ) + 1))) := by
      have hImg := acEquiv_applyAut autInvertX (acEquiv_autInvertX_millerSchuppP5_neg (m : ℤ))
      have hInv : autInvertX * autInvertX = 1 := by apply mulAut_f2_ext <;> simp
      have hFix : applyAut autInvertX (applyAut autInvertX (millerSchuppP5 (-((m : ℤ) + 1)))) =
          millerSchuppP5 (-((m : ℤ) + 1)) := by
        rw [← applyAut_mul, hInv, applyAut_one]
      rw [hFix] at hImg
      exact hImg.symm
    exact hL.trans ((acEquiv_applyAut autInvertX hPos).trans hR)

/-- **Theorem 5b (`σ_y`-Reflection Invariance of `P₂(n)` for Every Integer `n : ℤ`)**:
For every integer `n : ℤ`, `applyAut autInvertY (millerSchuppP2 n)` is Andrews–Curtis equivalent
to `millerSchuppP2 n`. -/
theorem acEquiv_autInvertY_millerSchuppP2 (n : ℤ) :
    ACEquiv (applyAut autInvertY (millerSchuppP2 n)) (millerSchuppP2 n) :=
  (millerSchuppP5_acEquiv_invertY_p2 n).symm.trans (millerSchuppP2_acEquiv_millerSchuppP5 n).symm

/-- Collapse #23 (`n = 4`): `MS(4, x⁻² y⁻¹ x² y⁻¹)` (class `18_3`) ~ `MS(4, y x² y x⁻²)` (class `18_1`). -/
theorem collapse_18_3_to_18_1 :
    ACEquiv (millerSchuppP2 4) (millerSchuppP5 4) :=
  millerSchuppP2_acEquiv_millerSchuppP5 4

/-- Collapse #24 (`n = 5`): `MS(5, x⁻² y⁻¹ x² y⁻¹)` (class `20_3`) ~ `MS(5, y x² y x⁻²)` (class `20_1`). -/
theorem collapse_20_3_to_20_1 :
    ACEquiv (millerSchuppP2 5) (millerSchuppP5 5) :=
  millerSchuppP2_acEquiv_millerSchuppP5 5

/-- Collapse #25 (`n = 6`): `MS(6, x⁻² y⁻¹ x² y⁻¹)` (class `22_4`) ~ `MS(6, y x² y x⁻²)` (class `22_1`). -/
theorem collapse_22_4_to_22_1 :
    ACEquiv (millerSchuppP2 6) (millerSchuppP5 6) :=
  millerSchuppP2_acEquiv_millerSchuppP5 6

/-- Collapse #26 (`n = 7`): `MS(7, x⁻² y⁻¹ x² y⁻¹)` (class `24_4`) ~ `MS(7, y x² y x⁻²)` (class `24_1`). -/
theorem collapse_24_4_to_24_1 :
    ACEquiv (millerSchuppP2 7) (millerSchuppP5 7) :=
  millerSchuppP2_acEquiv_millerSchuppP5 7

end TruthMines.AndrewsCurtisConjecture
