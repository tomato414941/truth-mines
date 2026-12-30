module

public import TruthMines.Core.GroupTheory.AbelianCharacterFourier

/-!
# Augmentation-matched transfers for integer circulant determinants

For any finite additive group `G` and odd prime `p`, the existing transfer vector
on `G × ZMod p` preserves augmentation at `k = 1` and multiplies the determinant by
the exact factor `k p² det(M)^p`. The proof uses a Fourier decomposition of the
second coordinate and the canonical rank-one constant-shift identity.

Extracted from the existing verified integer group-determinant proof; no
additional mathematical claim is made. The matrix throughout is Mathlib's
`Matrix.circulant`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.GroupTheory

open scoped BigOperators
open Finset Matrix Polynomial

/-! ## Augmentation-matched block-circulant transfer vector and exact determinant theorem -/

/-- The universal augmentation-matched block-circulant transfer vector on `G × ZMod p`:
* `(g, 0) ↦ v₁ g + (k - 2)`,
* `(g, 1) ↦ k + 1`,
* `(g, c) ↦ k` for `c ∉ {0, 1}`. -/
def transferVec {G : Type*} (p : ℕ) [NeZero p] (v₁ : G → ℤ) (k : ℤ) : G × ZMod p → ℤ :=
  fun x =>
    if x.2 = 0 then v₁ x.1 + (k - 2)
    else if x.2 = 1 then k + 1
    else k

/-- At `k = 1`, `transferVec p v₁ 1` preserves the augmentation-matching invariant
`∑ x, v x = |G × ZMod p|` whenever `∑ g, v₁ g = |G|` and `p ≥ 3`. -/
theorem sum_transferVec_one {G : Type*} [Fintype G] (p : ℕ) [NeZero p] (hp_odd : 3 ≤ p)
    (v₁ : G → ℤ) (hsum : ∑ g : G, v₁ g = (Fintype.card G : ℤ)) :
    ∑ x : G × ZMod p, transferVec p v₁ 1 x = (Fintype.card (G × ZMod p) : ℤ) := by
  have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  rw [Fintype.sum_prod_type_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : ZMod p)⟩)]
  have h_zero : ∑ g : G, transferVec p v₁ 1 (g, 0) = (Fintype.card G : ℤ) - (Fintype.card G : ℤ) := by
    simp [transferVec, Finset.sum_add_distrib, hsum]
  have h_one : ∑ g : G, transferVec p v₁ 1 (g, 1) = 2 * (Fintype.card G : ℤ) := by
    simp [transferVec, h01.symm]
    ring
  have h_rest : ∑ c ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
      ∑ g : G, transferVec p v₁ 1 (g, c) = ((p - 2 : ℕ) : ℤ) * (Fintype.card G : ℤ) := by
    have hterm : ∀ c ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
        ∑ g : G, transferVec p v₁ 1 (g, c) = (Fintype.card G : ℤ) := by
      intro c hc
      have hc1 : c ≠ 1 := (Finset.mem_erase.mp hc).1
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [transferVec, hc0, hc1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Nat.sub_sub,
      nsmul_eq_mul]
  rw [h_zero, h_one, h_rest, Fintype.card_prod, ZMod.card]
  have hp_sub : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := Nat.cast_sub (by omega)
  rw [hp_sub]
  push_cast
  ring

/-- **Exact augmentation-matched block-circulant determinant transfer**:
For every finite additive group `G`, every odd prime `p`, every `v₁ : G → ℤ` with
`∑ g : G, v₁ g = |G|`, and every integer `k : ℤ`,
`(Matrix.circulant (transferVec p v₁ k)).det = k * p^2 * (Matrix.circulant v₁).det^p`. -/
private theorem det_circulant_transferVec_eq_over_field {K : Type*} [Field K] [CharZero K]
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : 3 ≤ p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (v₁ : G → ℤ) (hsum : ∑ g : G, v₁ g = (Fintype.card G : ℤ)) (k : ℤ) :
    (Matrix.circulant (transferVec p v₁ k)).det = k * (p : ℤ) ^ 2 * (Matrix.circulant v₁).det ^ p := by
  classical
  have hζ_pow_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hζ_add : ∀ a b : ZMod p, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    intro a b
    rw [ZMod.val_add, hζ_pow_mod, pow_add]
  have hζ_mul : ∀ a b : ZMod p, ζ ^ (a * b).val = (ζ ^ a.val) ^ b.val := by
    intro a b
    rw [ZMod.val_mul, hζ_pow_mod, pow_mul]
  have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  let M_K : Matrix (G × ZMod p) (G × ZMod p) K :=
    (Matrix.circulant (transferVec p v₁ k)).map (Int.castRingHom K)
  let M₁_K : Matrix G G K := (Matrix.circulant v₁).map (Int.castRingHom K)
  have hM₁_det : M₁_K.det = (((Matrix.circulant v₁).det : ℤ) : K) := by
    simpa [M₁_K] using (RingHom.map_det (Int.castRingHom K) (Matrix.circulant v₁)).symm
  have hM_det : M_K.det = (((Matrix.circulant (transferVec p v₁ k)).det : ℤ) : K) := by
    simpa [M_K] using
      (RingHom.map_det (Int.castRingHom K) (Matrix.circulant (transferVec p v₁ k))).symm
  have hM₁_row : ∀ g : G, ∑ h : G, M₁_K g h = (Fintype.card G : K) := by
    intro g
    have hr := congrArg (Int.cast : ℤ → K) (circulant_row_sum v₁ g)
    rw [hsum, Int.cast_natCast, Int.cast_sum] at hr
    simpa [M₁_K, eq_intCast] using hr
  let F_mat : Matrix (G × ZMod p) (G × ZMod p) K :=
    Matrix.of fun x y => if x.1 = y.1 then ζ ^ (x.2 * y.2).val else 0
  let F_inv : Matrix (G × ZMod p) (G × ZMod p) K :=
    Matrix.of fun x y => if x.1 = y.1 then ζ ^ (-(x.2 * y.2)).val else 0
  have hF_prod : F_inv * F_mat = (p : K) • (1 : Matrix (G × ZMod p) (G × ZMod p) K) := by
    ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hg : g₁ = g₂
    · subst hg
      rw [Finset.sum_eq_single g₁]
      · by_cases hb : b₁ = b₂
        · subst hb
          simp only [F_inv, F_mat, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one]
          have hterm : ∀ c : ZMod p, ζ ^ (-(b₁ * c)).val * ζ ^ (c * b₁).val = 1 := by
            intro c
            rw [← hζ_add, mul_comm c b₁, neg_add_cancel, ZMod.val_zero, pow_zero]
          simp [hterm]
        · have hne_pair : (g₁, b₁) ≠ (g₁, b₂) := fun h => hb (congrArg Prod.snd h)
          simp only [F_inv, F_mat, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply,
            Matrix.one_apply_ne hne_pair, smul_eq_mul, mul_zero]
          have hsub_ne : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
          have hcop : Nat.Coprime (b₂ - b₁).val p := by
            refine (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
            have hpos : 0 < (b₂ - b₁).val :=
              Nat.pos_of_ne_zero fun hz => hsub_ne ((ZMod.val_eq_zero _).mp hz)
            have := Nat.le_of_dvd hpos hdvd
            have := (b₂ - b₁).val_lt
            omega
          let η : K := ζ ^ (b₂ - b₁).val
          have hη : IsPrimitiveRoot η p := hζ.pow_of_coprime _ hcop
          have hterm : ∀ c : ZMod p,
              ζ ^ (-(b₁ * c)).val * ζ ^ (c * b₂).val = η ^ c.val := by
            intro c
            rw [← hζ_add, show -(b₁ * c) + c * b₂ = (b₂ - b₁) * c by ring, hζ_mul]
          simp_rw [hterm]
          exact sum_zmod_pow_primitiveRoot_eq_zero hp.one_lt hη
      · intro x _ hxg
        have hgx : g₁ ≠ x := Ne.symm hxg
        simp [F_inv, hgx]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ g₁))
    · have hzero : ∀ x : G, ∑ c : ZMod p, F_inv (g₁, b₁) (x, c) * F_mat (x, c) (g₂, b₂) = 0 := by
        intro x
        by_cases hx : g₁ = x
        · subst hx; simp [F_mat, hg]
        · simp [F_inv, hx]
      have hne_pair : (g₁, b₁) ≠ (g₂, b₂) := fun h => hg (congrArg Prod.fst h)
      simp [hzero, Matrix.one_apply_ne hne_pair]
  have hF_det_ne : F_mat.det ≠ 0 := by
    intro hdet0
    have hmul := congrArg Matrix.det hF_prod
    rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hmul
    have hcard_pos : 0 < Fintype.card (G × ZMod p) := Fintype.card_pos_iff.mpr ⟨(0, 0)⟩
    have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact pow_ne_zero _ hp_ne hmul.symm
  let B : ZMod p → Matrix G G K := fun b =>
    Matrix.of fun g h =>
      ∑ d : ZMod p, ((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * b)).val
  have hintertwine : M_K * F_mat = F_mat * Matrix.blockDiagonal B := by
    ext ⟨g, a⟩ ⟨h, b⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL : ∑ x : G, ∑ c : ZMod p, M_K (g, a) (x, c) * F_mat (x, c) (h, b) =
        ∑ c : ZMod p, ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (c * b).val := by
      rw [Finset.sum_eq_single h]
      · simp [M_K, Matrix.circulant, F_mat]
      · intro x _ hxh; simp [F_mat, hxh]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ h))
    have hR : ∑ x : G, ∑ c : ZMod p, F_mat (g, a) (x, c) * Matrix.blockDiagonal B (x, c) (h, b) =
        ζ ^ (a * b).val * B b g h := by
      rw [Finset.sum_eq_single g]
      · rw [Finset.sum_eq_single b]
        · simp [F_mat, Matrix.blockDiagonal]
        · intro c _ hcb; simp [Matrix.blockDiagonal, hcb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ b))
      · intro x _ hxg
        have hgx : g ≠ x := Ne.symm hxg
        simp [F_mat, hgx]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ g))
    rw [hL, hR]
    dsimp only [B, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft a)
      (fun c => ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (c * b).val)
      (fun d => ζ ^ (a * b).val * (((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * b)).val))
      fun c => ?_
    change ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (c * b).val =
      ζ ^ (a * b).val * (((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (-((a - c) * b)).val)
    have hexp : ζ ^ (a * b).val * ζ ^ (-((a - c) * b)).val = ζ ^ (c * b).val := by
      rw [← hζ_add, show a * b + -((a - c) * b) = c * b by ring]
    calc
      ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (c * b).val
        = ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) *
            (ζ ^ (a * b).val * ζ ^ (-((a - c) * b)).val) := by rw [hexp]
      _ = ζ ^ (a * b).val *
            (((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (-((a - c) * b)).val) := by ring
  have hM_eq_B : M_K.det = ∏ b : ZMod p, (B b).det := by
    apply mul_right_cancel₀ hF_det_ne
    have hdet := congrArg Matrix.det hintertwine
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_blockDiagonal] at hdet
    simpa [mul_comm] using hdet
  have hB0 : (B 0).det = (k : K) * (p : K) * (((Matrix.circulant v₁).det : ℤ) : K) := by
    have hB0_mat : B 0 = Matrix.of (fun g h => M₁_K g h + ((p : K) * (k : K) - 1)) := by
      ext g h
      dsimp only [B, M₁_K, Matrix.circulant, Matrix.map_apply, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : ZMod p)⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
          ((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * 0)).val =
            ((p - 2 : ℕ) : K) * (k : K) := by
        have ht : ∀ d ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
            ((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * 0)).val = (k : K) := by
          intro d hd
          have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
          have hd0 : d ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
          simp [transferVec, hd0, hd1]
        rw [Finset.sum_congr rfl ht, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Nat.sub_sub,
          nsmul_eq_mul]
      rw [hrest]
      have hp_sub : ((p - 2 : ℕ) : K) = (p : K) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      simp only [transferVec, ↓reduceIte, h01.symm, mul_zero, neg_zero, ZMod.val_zero, pow_zero,
        mul_one, hp_sub, eq_intCast]
      push_cast
      ring
    rw [hB0_mat, det_add_const_of_row_sum_eq_card M₁_K _ hM₁_row, hM₁_det]
    ring
  have hBb : ∀ b ∈ Finset.univ.erase (0 : ZMod p),
      (B b).det = -(1 - ζ ^ (-b).val) * (((Matrix.circulant v₁).det : ℤ) : K) := by
    intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hneg_ne : -b ≠ 0 := neg_ne_zero.mpr hb0
    have hcop : Nat.Coprime (-b).val p := by
      refine (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
      have hpos : 0 < (-b).val :=
        Nat.pos_of_ne_zero fun hz => hneg_ne ((ZMod.val_eq_zero _).mp hz)
      have := Nat.le_of_dvd hpos hdvd
      have := (-b).val_lt
      omega
    let η : K := ζ ^ (-b).val
    have hη : IsPrimitiveRoot η p := hζ.pow_of_coprime _ hcop
    have hsum_η : ∑ d : ZMod p, η ^ d.val = 0 := sum_zmod_pow_primitiveRoot_eq_zero hp.one_lt hη
    have hBb_mat : B b = Matrix.of (fun g h => M₁_K g h + (η - 2)) := by
      ext g h
      dsimp only [B, M₁_K, Matrix.circulant, Matrix.map_apply, Matrix.of_apply]
      have hterm : ∀ d : ZMod p,
          ((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * b)).val =
            (k : K) * η ^ d.val +
              (if d = 0 then ((v₁ (g - h) : K) - 2) else if d = 1 then 1 else 0) * η ^ d.val := by
        intro d
        have hpow : ζ ^ (-(d * b)).val = η ^ d.val := by
          rw [show -(d * b) = (-b) * d by ring, hζ_mul]
        rw [hpow]
        by_cases hd0 : d = 0
        · subst hd0; simp [transferVec]; ring
        · by_cases hd1 : d = 1
          · subst hd1; simp [transferVec, h01.symm]; ring
          · simp [transferVec, hd0, hd1]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_η, mul_zero, zero_add]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : ZMod p)⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
          (if d = 0 then ((v₁ (g - h) : K) - 2) else if d = 1 then (1 : K) else 0) * η ^ d.val = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
        simp [hd0, hd1]
      rw [hrest, add_zero]
      have hval1 : (1 : ZMod p).val = 1 := by
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
      simp [h01.symm, hval1, eq_intCast]
      ring
    rw [hBb_mat, det_add_const_of_row_sum_eq_card M₁_K _ hM₁_row, hM₁_det]
    ring
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod p)), hB0,
    Finset.prod_congr rfl hBb] at hM_eq_B
  have hprod_split :
      (∏ b ∈ Finset.univ.erase (0 : ZMod p),
        (-(1 - ζ ^ (-b).val) * (((Matrix.circulant v₁).det : ℤ) : K))) =
        (∏ b ∈ Finset.univ.erase (0 : ZMod p), (-1 : K)) *
          ((∏ b ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ (-b).val)) *
            (∏ b ∈ Finset.univ.erase (0 : ZMod p), (((Matrix.circulant v₁).det : ℤ) : K))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => by ring
  have hcard_erase : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hsign : (∏ b ∈ Finset.univ.erase (0 : ZMod p), (-1 : K)) = 1 := by
    rw [Finset.prod_const, hcard_erase]
    have hp_odd_mod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have heven : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
    exact heven.neg_one_pow
  have hneg_bij : (∏ b ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ (-b).val)) =
      (∏ c ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ c.val)) := by
    refine Finset.prod_bij (fun b _ => -b) ?_ ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hb).1, Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ h; exact neg_injective h
    · intro c hc
      exact ⟨-c, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hc).1,
        Finset.mem_univ _⟩, neg_neg c⟩
    · intro _ _; rfl
  have hprod_det : (∏ b ∈ Finset.univ.erase (0 : ZMod p), (((Matrix.circulant v₁).det : ℤ) : K)) =
      (((Matrix.circulant v₁).det : ℤ) : K) ^ (p - 1) := by
    rw [Finset.prod_const, hcard_erase]
  rw [hprod_split, hsign, one_mul, hneg_bij, prod_zmod_one_sub_pow_isPrimitiveRoot hζ, hprod_det]
    at hM_eq_B
  have hpow_p : ∀ x : K, x * x ^ (p - 1) = x ^ p := by
    intro x
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp.pos]
  have hfinal_K : (((Matrix.circulant (transferVec p v₁ k)).det : ℤ) : K) =
      ((k * (p : ℤ) ^ 2 * (Matrix.circulant v₁).det ^ p : ℤ) : K) := by
    rw [← hM_det, hM_eq_B]
    calc
      (k : K) * (p : K) * (((Matrix.circulant v₁).det : ℤ) : K) * ((p : K) * (((Matrix.circulant v₁).det : ℤ) : K) ^ (p - 1))
        = (k : K) * (p : K) ^ 2 * ((((Matrix.circulant v₁).det : ℤ) : K) * (((Matrix.circulant v₁).det : ℤ) : K) ^ (p - 1)) := by ring
      _ = (k : K) * (p : K) ^ 2 * (((Matrix.circulant v₁).det : ℤ) : K) ^ p := by rw [hpow_p]
      _ = ((k * (p : ℤ) ^ 2 * (Matrix.circulant v₁).det ^ p : ℤ) : K) := by push_cast; ring
  exact Int.cast_injective hfinal_K

/-- **Exact augmentation-matched block-circulant determinant transfer**:
For every finite additive group `G`, every odd prime `p`, every `v₁ : G → ℤ` with
`∑ g : G, v₁ g = |G|`, and every integer `k : ℤ`,
`(Matrix.circulant (transferVec p v₁ k)).det = k * p^2 * (Matrix.circulant v₁).det^p`. -/
theorem det_circulant_transferVec_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : 3 ≤ p)
    (v₁ : G → ℤ) (hsum : ∑ g : G, v₁ g = (Fintype.card G : ℤ)) (k : ℤ) :
    (Matrix.circulant (transferVec p v₁ k)).det = k * (p : ℤ) ^ 2 * (Matrix.circulant v₁).det ^ p := by
  obtain ⟨ζ, hζ⟩ := exists_charZero_primitiveRoot_pos p hp.pos
  exact det_circulant_transferVec_eq_over_field hp hp_odd hζ v₁ hsum k

end TruthMines.Core.GroupTheory
