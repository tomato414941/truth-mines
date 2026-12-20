module

public import TruthMines.LennardJonesClusterDiameter.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Face-Centered Cubic Cluster Upper Bound on 3D Lennard-Jones Ground-State Energy

Constructs an explicit collision-free `N`-particle cluster `fccCluster N : Fin N → ℝ³` on a
rationally scaled sheared-basis face-centered cubic (FCC) lattice
`(u, v, w) ↦ (687 / 1000) · (u + v, u + w, v + w)` and proves the all-`N` energy upper bound

`ljEnergy (fccCluster N) ≤ -(213 / 25) * (N : ℝ) + 231 * (N : ℝ) ^ ((2 : ℝ) / 3) + 4354`.

Because the nearest-neighbor squared distance `2 · (687 / 1000)² = 943938 / 1000000` satisfies
`(943938 / 1000000)³ > 1 / 2`, *every* distinct pair of points on this scaled FCC lattice lies in
the attractive regime `V_LJ(dist(p, q)) ≤ 0`, allowing interior-cube pair sums over the first 20
even lattice shells `q ∈ {2, 4, ..., 40}` inside `[-4, 4]³ \ {0}` to lower-bound the total binding
energy without positive tail corrections.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LennardJonesClusterDiameter

open TruthMines.QuaternionRotation

/-- Rational lattice scale `a = 687 / 1000` placing the FCC nearest-neighbor distance
`√2 · a ≈ 0.971565` inside the attractive basin `(2 a²)³ > 1 / 2` near the bulk FCC equilibrium. -/
noncomputable def fccScale : ℝ := 687 / 1000

/-- Sheared integer quadratic form `(du + dv)² + (du + dw)² + (dv + dw)²` measuring squared
unscaled Euclidean distance on the FCC lattice. -/
def fccQuad (du dv dw : ℤ) : ℤ :=
  (du + dv) ^ 2 + (du + dw) ^ 2 + (dv + dw) ^ 2

/-- Sheared-basis parameterization of the scaled face-centered cubic lattice in `ℝ³`. -/
noncomputable def fccLattice (u v w : ℤ) : Space3 :=
  mk3 (fccScale * ((u + v : ℤ) : ℝ))
      (fccScale * ((u + w : ℤ) : ℝ))
      (fccScale * ((v + w : ℤ) : ℝ))

theorem fccLattice_injective :
    ∀ {u₁ v₁ w₁ u₂ v₂ w₂ : ℤ},
      fccLattice u₁ v₁ w₁ = fccLattice u₂ v₂ w₂ →
      u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  intro u₁ v₁ w₁ u₂ v₂ w₂ h
  have h0 := congrArg (fun x : Space3 => x 0) h
  have h1 := congrArg (fun x : Space3 => x 1) h
  have h2 := congrArg (fun x : Space3 => x 2) h
  simp only [fccLattice, mk3, fccScale, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have ha : (687 / 1000 : ℝ) ≠ 0 := by norm_num
  have e0 : (u₁ + v₁ : ℤ) = u₂ + v₂ := by
    exact_mod_cast mul_left_cancel₀ ha h0
  have e1 : (u₁ + w₁ : ℤ) = u₂ + w₂ := by
    exact_mod_cast mul_left_cancel₀ ha h1
  have e2 : (v₁ + w₁ : ℤ) = v₂ + w₂ := by
    exact_mod_cast mul_left_cancel₀ ha h2
  omega

theorem dist_sq_fccLattice (u₁ v₁ w₁ u₂ v₂ w₂ : ℤ) :
    dist (fccLattice u₁ v₁ w₁) (fccLattice u₂ v₂ w₂) ^ 2 =
      fccScale ^ 2 * ((fccQuad (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) : ℤ) : ℝ) := by
  rw [dist_eq_norm, norm_sq_eq_three]
  simp [fccLattice, fccQuad]
  ring

theorem two_le_fccQuad_of_ne {du dv dw : ℤ} (hne : ¬ (du = 0 ∧ dv = 0 ∧ dw = 0)) :
    2 ≤ fccQuad du dv dw := by
  let q0 : ℤ := du ^ 2 + dv ^ 2 + dw ^ 2 + du * dv + du * dw + dv * dw
  have hfac : fccQuad du dv dw = 2 * q0 := by
    dsimp [fccQuad, q0]; ring
  have hnn : 0 ≤ fccQuad du dv dw := by
    unfold fccQuad; positivity
  by_cases hzero : fccQuad du dv dw = 0
  · exfalso
    unfold fccQuad at hzero
    have s0 : 0 ≤ (du + dv) ^ 2 := sq_nonneg _
    have s1 : 0 ≤ (du + dw) ^ 2 := sq_nonneg _
    have s2 : 0 ≤ (dv + dw) ^ 2 := sq_nonneg _
    have z0 : (du + dv) ^ 2 = 0 := by linarith
    have z1 : (du + dw) ^ 2 = 0 := by linarith
    have z2 : (dv + dw) ^ 2 = 0 := by linarith
    have l0 : du + dv = 0 := sq_eq_zero_iff.mp z0
    have l1 : du + dw = 0 := sq_eq_zero_iff.mp z1
    have l2 : dv + dw = 0 := sq_eq_zero_iff.mp z2
    exact hne ⟨by omega, by omega, by omega⟩
  · omega

/-- Every distinct pair of points on the scaled FCC lattice satisfies `V_LJ(dist(p, q)) ≤ 0`. -/
theorem ljPairPotential_fccLattice_le_zero {u₁ v₁ w₁ u₂ v₂ w₂ : ℤ}
    (hne : ¬ (u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂)) :
    ljPairPotential (dist (fccLattice u₁ v₁ w₁) (fccLattice u₂ v₂ w₂)) ≤ 0 := by
  apply ljPairPotential_le_zero_of_half_le_pow_six
  have hne' : ¬ (u₁ - u₂ = 0 ∧ v₁ - v₂ = 0 ∧ w₁ - w₂ = 0) := by
    intro h; exact hne ⟨by omega, by omega, by omega⟩
  have hq : (2 : ℝ) ≤ ((fccQuad (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) : ℤ) : ℝ) := by
    exact_mod_cast two_le_fccQuad_of_ne hne'
  have hd2 : (943938 / 1000000 : ℝ) ≤
      dist (fccLattice u₁ v₁ w₁) (fccLattice u₂ v₂ w₂) ^ 2 := by
    rw [dist_sq_fccLattice, fccScale]
    linarith
  have hpow6 :
      dist (fccLattice u₁ v₁ w₁) (fccLattice u₂ v₂ w₂) ^ 6 =
        (dist (fccLattice u₁ v₁ w₁) (fccLattice u₂ v₂ w₂) ^ 2) ^ 3 := by ring
  rw [hpow6]
  have hcube : ((943938 / 1000000 : ℝ) ^ 3) ≤
      (dist (fccLattice u₁ v₁ w₁) (fccLattice u₂ v₂ w₂) ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hd2 3
  linarith [show (1 / 2 : ℝ) ≤ (943938 / 1000000 : ℝ) ^ 3 by norm_num]

/-! ## Integer Cube Side `⌊N^{1/3}⌋` and Collision-Free `N`-Particle FCC Cluster -/

/-- Helper search returning the largest `m ≤ k` with `m³ ≤ N`. -/
def fccCubeSideLoop (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if (k + 1) ^ 3 ≤ N then k + 1 else fccCubeSideLoop N k

/-- Integer cube side `m = ⌊N^{1/3}⌋` satisfying `m³ ≤ N < (m + 1)³`. -/
def fccCubeSide (N : ℕ) : ℕ :=
  fccCubeSideLoop N N

private theorem fccCubeSideLoop_pow_three_le (N : ℕ) :
    ∀ k : ℕ, (fccCubeSideLoop N k) ^ 3 ≤ N
  | 0 => by simp [fccCubeSideLoop]
  | k + 1 => by
      unfold fccCubeSideLoop
      split_ifs with h
      · exact h
      · exact fccCubeSideLoop_pow_three_le N k

private theorem lt_succ_fccCubeSideLoop_pow_three (N : ℕ) :
    ∀ k : ℕ, N < (k + 1) ^ 3 → N < (fccCubeSideLoop N k + 1) ^ 3
  | 0, h => by simpa [fccCubeSideLoop] using h
  | k + 1, h => by
      unfold fccCubeSideLoop
      split_ifs with hle
      · exact h
      · exact lt_succ_fccCubeSideLoop_pow_three N k (lt_of_not_ge hle)

theorem fccCubeSide_pow_three_le (N : ℕ) : (fccCubeSide N) ^ 3 ≤ N :=
  fccCubeSideLoop_pow_three_le N N

theorem lt_succ_fccCubeSide_pow_three (N : ℕ) : N < (fccCubeSide N + 1) ^ 3 :=
  lt_succ_fccCubeSideLoop_pow_three N N (by
    have h : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
    omega)

/-- Injection of `Fin N` into `ℤ³` filling the integer cube `{0, ..., m - 1}³` (`m = ⌊N^{1/3}⌋`)
first and placing the remaining `N - m³` particles along the exterior ray `(m + i, 0, 0)`. -/
def fccIndexCoord (N : ℕ) (i : Fin N) : ℤ × ℤ × ℤ :=
  let m := fccCubeSide N
  if i.1 < m ^ 3 then
    (((i.1 % m : ℕ) : ℤ), (((i.1 / m % m : ℕ) : ℤ)), (((i.1 / (m * m) : ℕ) : ℤ)))
  else
    (((m + i.1 : ℕ) : ℤ), 0, 0)

/-- Explicit `N`-particle collision-free test configuration on the scaled FCC lattice. -/
noncomputable def fccCluster (N : ℕ) (i : Fin N) : Space3 :=
  let c := fccIndexCoord N i
  fccLattice c.1 c.2.1 c.2.2

theorem fccIndexCoord_injective (N : ℕ) : Function.Injective (fccIndexCoord N) := by
  intro i j hij
  dsimp only [fccIndexCoord] at hij
  set m := fccCubeSide N
  by_cases hi : i.1 < m ^ 3
  · have hm : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hi
      omega
    by_cases hj : j.1 < m ^ 3
    · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq, Int.natCast_inj] at hij
      rcases hij with ⟨h0, h1, h2⟩
      have hdiv_i : i.1 / m = i.1 / m % m + m * (i.1 / (m * m)) := by
        rw [← Nat.div_div_eq_div_mul]
        exact (Nat.mod_add_div (i.1 / m) m).symm
      have hdiv_j : j.1 / m = j.1 / m % m + m * (j.1 / (m * m)) := by
        rw [← Nat.div_div_eq_div_mul]
        exact (Nat.mod_add_div (j.1 / m) m).symm
      have hi_eq : i.1 = i.1 % m + m * (i.1 / m) := (Nat.mod_add_div i.1 m).symm
      have hj_eq : j.1 = j.1 % m + m * (j.1 / m) := (Nat.mod_add_div j.1 m).symm
      ext
      rw [hi_eq, hj_eq, hdiv_i, hdiv_j, h0, h1, h2]
    · exfalso
      simp only [hi, hj, ↓reduceIte, Prod.mk.injEq, Int.natCast_inj] at hij
      have hmod : i.1 % m < m := Nat.mod_lt i.1 hm
      omega
  · by_cases hj : j.1 < m ^ 3
    · exfalso
      have hm : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        rw [hm_eq] at hj
        omega
      simp only [hi, hj, ↓reduceIte, Prod.mk.injEq, Int.natCast_inj] at hij
      have hmod : j.1 % m < m := Nat.mod_lt j.1 hm
      omega
    · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq, Int.natCast_inj] at hij
      ext
      omega

theorem fccCluster_injective (N : ℕ) : Function.Injective (fccCluster N) := by
  intro i j hij
  apply fccIndexCoord_injective N
  have h := fccLattice_injective hij
  rcases hci : fccIndexCoord N i with ⟨u₁, v₁, w₁⟩
  rcases hcj : fccIndexCoord N j with ⟨u₂, v₂, w₂⟩
  simp only [hci, hcj] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

theorem ljPairPotential_fccCluster_le_zero {N : ℕ} {i j : Fin N} (hne : j ≠ i) :
    ljPairPotential (dist (fccCluster N i) (fccCluster N j)) ≤ 0 := by
  unfold fccCluster
  apply ljPairPotential_fccLattice_le_zero
  intro h
  apply hne
  apply fccIndexCoord_injective N
  rcases hci : fccIndexCoord N i with ⟨u₁, v₁, w₁⟩
  rcases hcj : fccIndexCoord N j with ⟨u₂, v₂, w₂⟩
  simp only [hci, hcj] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Encoding of a cube grid point `(u, v, w) ∈ {0, ..., m - 1}³` into `Fin N`. -/
def fccEncode {N : ℕ} {u v w : ℕ}
    (hu : u < fccCubeSide N) (hv : v < fccCubeSide N) (hw : w < fccCubeSide N) : Fin N :=
  let m := fccCubeSide N
  ⟨u + m * (v + m * w), by
    have hpow := fccCubeSide_pow_three_le N
    have h1 : v + m * w + 1 ≤ m * m := by nlinarith
    have h2 : u + m * (v + m * w) < m * (m * m) := by nlinarith
    have h3 : m * (m * m) = m ^ 3 := by ring
    dsimp only [m] at *
    omega⟩

theorem fccIndexCoord_fccEncode {N : ℕ} {u v w : ℕ}
    (hu : u < fccCubeSide N) (hv : v < fccCubeSide N) (hw : w < fccCubeSide N) :
    fccIndexCoord N (fccEncode hu hv hw) = ((u : ℤ), (v : ℤ), (w : ℤ)) := by
  set m := fccCubeSide N
  have hm : 0 < m := by omega
  have hlt : u + m * (v + m * w) < m ^ 3 := by
    have h1 : v + m * w + 1 ≤ m * m := by nlinarith
    have h2 : u + m * (v + m * w) < m * (m * m) := by nlinarith
    have h3 : m * (m * m) = m ^ 3 := by ring
    omega
  unfold fccIndexCoord fccEncode
  simp only [show fccCubeSide N = m from rfl, hlt, ↓reduceIte]
  have hmod0 : (u + m * (v + m * w)) % m = u := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hdiv0 : (u + m * (v + m * w)) / m = v + m * w := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hu, zero_add]
  have hmod1 : (u + m * (v + m * w)) / m % m = v := by
    rw [hdiv0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  have hdiv1 : (u + m * (v + m * w)) / (m * m) = w := by
    rw [← Nat.div_div_eq_div_mul, hdiv0, Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hv, zero_add]
  rw [hmod0, hmod1, hdiv1]

theorem fccCluster_fccEncode {N : ℕ} {u v w : ℕ}
    (hu : u < fccCubeSide N) (hv : v < fccCubeSide N) (hw : w < fccCubeSide N) :
    fccCluster N (fccEncode hu hv hw) = fccLattice (u : ℤ) (v : ℤ) (w : ℤ) := by
  unfold fccCluster
  rw [fccIndexCoord_fccEncode]

/-! ## Interior-Cube Shell Summation over `[-4, 4]³ \ {0}` -/

private def fccBoxVec (p : Fin 9 × Fin 9 × Fin 9) : ℤ × ℤ × ℤ :=
  (((p.1.1 : ℤ) - 4), (((p.2.1.1 : ℤ) - 4)), (((p.2.2.1 : ℤ) - 4)))

private def fccShell (s : Fin 20) : Finset (Fin 9 × Fin 9 × Fin 9) :=
  Finset.univ.filter fun p =>
    fccQuad (fccBoxVec p).1 (fccBoxVec p).2.1 (fccBoxVec p).2.2 = 2 * ((s.1 : ℤ) + 1)

private def fccShellCard (s : Fin 20) : ℕ :=
  ![12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48, 12, 30, 12, 36, 24] s

private theorem card_fccShell (s : Fin 20) : (fccShell s).card = fccShellCard s := by
  unfold fccShell
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, fccBoxVec]
  fin_cases s <;> decide

private theorem pairwiseDisjoint_fccShell :
    (↑(Finset.univ : Finset (Fin 20)) : Set (Fin 20)).PairwiseDisjoint fccShell := by
  intro s₁ _ s₂ _ hne
  change Disjoint (fccShell s₁) (fccShell s₂)
  unfold fccShell
  rw [Finset.disjoint_filter]
  intro p _ h1 h2
  apply hne
  rw [h1] at h2
  exact Fin.ext (by omega)

private theorem fccShell_sum_le :
    (∑ s : Fin 20, (fccShellCard s : ℝ) *
      (((fccScale ^ 2 * (2 * ((s.1 : ℝ) + 1))) ^ 6)⁻¹ -
        2 * ((fccScale ^ 2 * (2 * ((s.1 : ℝ) + 1))) ^ 3)⁻¹)) ≤ -(426 / 25 : ℝ) := by
  unfold fccScale fccShellCard
  norm_num [Fin.sum_univ_succ]

private noncomputable def fccRowEnergy {N : ℕ} (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≠ i), ljPairPotential (dist (fccCluster N i) (fccCluster N j))

private theorem fccRowEnergy_nonpos {N : ℕ} (i : Fin N) : fccRowEnergy i ≤ 0 :=
  Finset.sum_nonpos fun _ hj =>
    ljPairPotential_fccCluster_le_zero (Finset.mem_filter.mp hj).2

private def fccIntEnc {N : ℕ} (hm : 8 ≤ fccCubeSide N)
    (q : Fin (fccCubeSide N - 8) × Fin (fccCubeSide N - 8) × Fin (fccCubeSide N - 8)) : Fin N :=
  fccEncode (u := q.1.1 + 4) (v := q.2.1.1 + 4) (w := q.2.2.1 + 4)
    (by omega) (by omega) (by omega)

private theorem fccIntEnc_injective {N : ℕ} (hm : 8 ≤ fccCubeSide N) :
    Function.Injective (fccIntEnc hm) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have hc := congrArg (fccIndexCoord N) h
  simp only [fccIntEnc, fccIndexCoord_fccEncode, Prod.mk.injEq, Int.natCast_inj] at hc
  rcases hc with ⟨h1, h2, h3⟩
  have e1 : a₁ = a₂ := Fin.ext (by omega)
  have e2 : b₁ = b₂ := Fin.ext (by omega)
  have e3 : c₁ = c₂ := Fin.ext (by omega)
  subst e1 e2 e3
  rfl

private def fccNbEnc {N : ℕ} (hm : 8 ≤ fccCubeSide N)
    (q : Fin (fccCubeSide N - 8) × Fin (fccCubeSide N - 8) × Fin (fccCubeSide N - 8))
    (p : Fin 9 × Fin 9 × Fin 9) : Fin N :=
  fccEncode (u := q.1.1 + p.1.1) (v := q.2.1.1 + p.2.1.1) (w := q.2.2.1 + p.2.2.1)
    (by omega) (by omega) (by omega)

private theorem fccNbEnc_injective {N : ℕ} (hm : 8 ≤ fccCubeSide N)
    (q : Fin (fccCubeSide N - 8) × Fin (fccCubeSide N - 8) × Fin (fccCubeSide N - 8)) :
    Function.Injective (fccNbEnc hm q) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have hc := congrArg (fccIndexCoord N) h
  simp only [fccNbEnc, fccIndexCoord_fccEncode, Prod.mk.injEq, Int.natCast_inj] at hc
  rcases hc with ⟨h1, h2, h3⟩
  have e1 : a₁ = a₂ := Fin.ext (by omega)
  have e2 : b₁ = b₂ := Fin.ext (by omega)
  have e3 : c₁ = c₂ := Fin.ext (by omega)
  subst e1 e2 e3
  rfl

private theorem fccRowEnergy_intEnc_le {N : ℕ} (hm : 8 ≤ fccCubeSide N)
    (q : Fin (fccCubeSide N - 8) × Fin (fccCubeSide N - 8) × Fin (fccCubeSide N - 8)) :
    fccRowEnergy (fccIntEnc hm q) ≤ -(426 / 25 : ℝ) := by
  unfold fccRowEnergy
  let S_shells : Finset (Fin 9 × Fin 9 × Fin 9) := Finset.univ.biUnion fccShell
  have hsub : S_shells.image (fccNbEnc hm q) ⊆ Finset.univ.filter (· ≠ fccIntEnc hm q) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨s, _, hps⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    have hc := congrArg (fccIndexCoord N) heq
    simp only [fccNbEnc, fccIntEnc, fccIndexCoord_fccEncode, Prod.mk.injEq, Int.natCast_inj] at hc
    rcases hc with ⟨h1, h2, h3⟩
    have hp4 : p.1.1 = 4 ∧ p.2.1.1 = 4 ∧ p.2.2.1 = 4 := ⟨by omega, by omega, by omega⟩
    have hps_q := (Finset.mem_filter.mp hps).2
    simp only [fccBoxVec, hp4.1, hp4.2.1, hp4.2.2, fccQuad] at hps_q
    omega
  have hle_sub :
      (∑ j ∈ Finset.univ.filter (· ≠ fccIntEnc hm q),
        ljPairPotential (dist (fccCluster N (fccIntEnc hm q)) (fccCluster N j))) ≤
      ∑ j ∈ S_shells.image (fccNbEnc hm q),
        ljPairPotential (dist (fccCluster N (fccIntEnc hm q)) (fccCluster N j)) :=
    Finset.sum_le_sum_of_subset_of_nonpos hsub fun j hj _ =>
      ljPairPotential_fccCluster_le_zero (Finset.mem_filter.mp hj).2
  rw [Finset.sum_image (fun a _ b _ h => fccNbEnc_injective hm q h)] at hle_sub
  dsimp only [S_shells] at hle_sub
  rw [Finset.sum_biUnion pairwiseDisjoint_fccShell] at hle_sub
  refine hle_sub.trans (le_trans ?_ fccShell_sum_le)
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  have hconst : ∀ p ∈ fccShell s,
      ljPairPotential (dist (fccCluster N (fccIntEnc hm q)) (fccCluster N (fccNbEnc hm q p))) =
        ((fccScale ^ 2 * (2 * ((s.1 : ℝ) + 1))) ^ 6)⁻¹ -
          2 * ((fccScale ^ 2 * (2 * ((s.1 : ℝ) + 1))) ^ 3)⁻¹ := by
    intro p hp
    have hps := (Finset.mem_filter.mp hp).2
    rw [ljPairPotential_eq_inv_pow]
    have hd2 :
        dist (fccCluster N (fccIntEnc hm q)) (fccCluster N (fccNbEnc hm q p)) ^ 2 =
          fccScale ^ 2 * (2 * ((s.1 : ℝ) + 1)) := by
      rw [dist_comm]
      simp only [fccIntEnc, fccNbEnc, fccCluster_fccEncode, dist_sq_fccLattice]
      have hd1 : (((q.1.1 + p.1.1 : ℕ) : ℤ) - ((q.1.1 + 4 : ℕ) : ℤ)) = (fccBoxVec p).1 := by
        dsimp [fccBoxVec]; omega
      have hd2' : (((q.2.1.1 + p.2.1.1 : ℕ) : ℤ) - ((q.2.1.1 + 4 : ℕ) : ℤ)) =
          (fccBoxVec p).2.1 := by
        dsimp [fccBoxVec]; omega
      have hd3 : (((q.2.2.1 + p.2.2.1 : ℕ) : ℤ) - ((q.2.2.1 + 4 : ℕ) : ℤ)) =
          (fccBoxVec p).2.2 := by
        dsimp [fccBoxVec]; omega
      rw [hd1, hd2', hd3, hps]
      push_cast
      ring
    set d := dist (fccCluster N (fccIntEnc hm q)) (fccCluster N (fccNbEnc hm q p))
    have h6 : d ^ 6 = (d ^ 2) ^ 3 := by ring
    have h12 : d ^ 12 = (d ^ 2) ^ 6 := by ring
    rw [h12, h6, hd2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_fccShell]

/-- **All-`N` FCC Cluster Upper Bound**: for every `N : ℕ`, the explicit collision-free scaled
FCC cluster `fccCluster N` has Lennard-Jones energy at most
`-(213 / 25) * N + 231 * N^{2/3} + 4354`. -/
theorem ljEnergy_fccCluster_le (N : ℕ) :
    ljEnergy (fccCluster N) ≤
      -(213 / 25 : ℝ) * (N : ℝ) + 231 * (N : ℝ) ^ ((2 : ℝ) / 3) + 4354 := by
  set m := fccCubeSide N
  have hm_pow : m ^ 3 ≤ N := fccCubeSide_pow_three_le N
  have hN_lt : N < (m + 1) ^ 3 := lt_succ_fccCubeSide_pow_three N
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  by_cases hm : 8 ≤ m
  · have h2E : 2 * ljEnergy (fccCluster N) = ∑ i : Fin N, fccRowEnergy i :=
      two_mul_ljEnergy_eq_sum_ne (fccCluster N)
    let intSet := (Finset.univ :
      Finset (Fin (m - 8) × Fin (m - 8) × Fin (m - 8))).image (fccIntEnc hm)
    have hsub : (∑ i : Fin N, fccRowEnergy i) ≤ ∑ i ∈ intSet, fccRowEnergy i :=
      Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ intSet)
        fun i _ _ => fccRowEnergy_nonpos i
    dsimp only [intSet] at hsub
    rw [Finset.sum_image (fun a _ b _ h => fccIntEnc_injective hm h)] at hsub
    have hsum_int :
        (∑ q : Fin (m - 8) × Fin (m - 8) × Fin (m - 8), fccRowEnergy (fccIntEnc hm q)) ≤
          ((m - 8 : ℕ) : ℝ) ^ 3 * (-(426 / 25 : ℝ)) := by
      refine (Finset.sum_le_sum fun q _ => fccRowEnergy_intEnc_le hm q).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard :
          (Finset.univ : Finset (Fin (m - 8) × Fin (m - 8) × Fin (m - 8))).card =
            (m - 8) ^ 3 := by
        simp; ring
      rw [hcard]
      push_cast
      linarith
    have hE_int : ljEnergy (fccCluster N) ≤ -(213 / 25 : ℝ) * ((m - 8 : ℕ) : ℝ) ^ 3 := by
      linarith
    have hm_sub_cast : ((m - 8 : ℕ) : ℝ) = (m : ℝ) - 8 := Nat.cast_sub hm
    have hN_le_m1 : (N : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by
      have : N ≤ (m + 1) ^ 3 := hN_lt.le
      exact_mod_cast this
    have hm3_le_N : (m : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hm_pow
    have hm_ge8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpoly : (N : ℝ) - 27 * (m : ℝ) ^ 2 ≤ ((m - 8 : ℕ) : ℝ) ^ 3 := by
      rw [hm_sub_cast]
      nlinarith
    have hm2_le_rpow : (m : ℝ) ^ 2 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hr1 : ((m : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hm3_le_N (by norm_num)
      have hr2 : ((m : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg m)]
        norm_num
      rwa [hr2] at hr1
    nlinarith
  · have hm_le : m ≤ 7 := by omega
    have hN_le : N ≤ 511 := by
      have : (m + 1) ^ 3 ≤ 8 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hN_real : (N : ℝ) ≤ 511 := by exact_mod_cast hN_le
    have hE_nonpos : ljEnergy (fccCluster N) ≤ 0 := by
      have h2E := two_mul_ljEnergy_eq_sum_ne (fccCluster N)
      have hsum :
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i),
            ljPairPotential (dist (fccCluster N i) (fccCluster N j))) ≤ 0 :=
        Finset.sum_nonpos fun i _ => fccRowEnergy_nonpos i
      linarith
    linarith

end TruthMines.LennardJonesClusterDiameter
