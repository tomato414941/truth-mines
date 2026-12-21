module

public import TruthMines.BoundedDepthSymmetricIPS.Defs
import TruthMines.BoundedDepthSymmetricIPS.CycleIndistinguishability
import TruthMines.BoundedDepthSymmetricIPS.UpperBound

/-!
# Super-Polynomial Lower Bounds for Bounded-Depth Symmetric Ideal Proof Systems

Unconditional super-polynomial size lower bounds (`n^{Ω(log n / Δ)}`, explicitly
`2^{(r / 3)(r / (8 Δ))} ≤ C.size` for all `1 ≤ Δ` with `24 Δ ≤ r`) against bounded-depth
`(Sym_n × Sym_n)`-symmetric `IPS_LIN'` (and `IPS_LIN`) refutations—with **no** multilinearity
restriction and **no** semantic degree restriction—on the polynomial-degree `(Sym_n × Sym_n)`-
invariant Boolean polynomial equation system `bijTraceAxiom r` (`n = 2^{r + 1}`) over `ℚ`,
paired with an explicit polynomial-size (`≤ 64 (r + 2) n^6`), `O(log n)`-depth (`≤ 12 r + 32`)
`(Sym_n × Sym_n)`-symmetric `y`-linear IPS refutation of the same system:

* Anuj Dawar, Erich Grädel, Leon Kullmann, and Benedikt Pago,
  *Symmetric Proofs in the Ideal Proof System*, MFCS 2025, LIPIcs vol. 345,
  pp. 40:1–40:18 (`arXiv:2504.16820`); Benedikt Pago, PC25 Workshop Slides, p. 20.
* Anuj Dawar, Prateek Dwivedi, Benedikt Pago, and Tim Seppelt,
  *Depth Hierarchies for Symmetric Algebraic Circuits*, `arXiv:2611.23541` (November 2026),
  Section 1.3 (p. 9).
-/

@[expose] public section

namespace TruthMines.BoundedDepthSymmetricIPS

open TruthMines.CFILinearSymmetricIPS

private lemma nat_lt_two_pow : ∀ a : ℕ, a < 2 ^ a
  | 0 => by decide
  | a + 1 => by
      have ih := nat_lt_two_pow a
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      rw [pow_succ]
      omega

private lemma two_mul_add_two_le_two_pow : ∀ a : ℕ, 3 ≤ a → 2 * a + 2 ≤ 2 ^ a
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | a + 4, _ => by
      have ih := two_mul_add_two_le_two_pow (a + 3) (by omega)
      have hstep : 2 ^ (a + 4) = 2 * 2 ^ (a + 3) := by rw [pow_succ]; ring
      omega

private lemma pow_le_factorial_add (M : ℕ) : ∀ K : ℕ, M ^ K ≤ Nat.factorial (M + K)
  | 0 => by have := Nat.factorial_pos M; simp; omega
  | K + 1 => by
      rw [pow_succ, Nat.add_succ, Nat.factorial_succ, mul_comm (M + K + 1)]
      exact Nat.mul_le_mul (pow_le_factorial_add M K) (by omega)

/-- **Logarithmic-depth, polynomial-size `(Sym_n × Sym_n)`-symmetric `IPS_LIN` upper bound:**
For every `r ∈ ℕ` (`n = 2^{r + 1}`), the unsatisfiable bipartite bijection-trace polynomial
system `bijTraceAxiom r` over `ℚ` admits an explicit `(Sym_n × Sym_n)`-symmetric `y`-linear
Ideal Proof System refutation of depth at most `12 r + 32` (`O(log n)`) and gate size at most
`64 (r + 2) n^6` (`O(n^6 log n)`). -/
theorem bijTrace_log_depth_sym_ips_lin_upper_bound (r : ℕ) :
    ∃ C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ,
      IsSymLinearIPSRefutation (bijTraceAxiom r)
        (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C ∧
      circuitDepth C ≤ 12 * r + 32 ∧
      C.size ≤ 64 * (r + 2) * (dimN r) ^ 6 :=
  bijTrace_log_depth_sym_ips_lin_upper_bound_proof r

/-- **Parameterized bounded-depth `(Sym_n × Sym_n)`-symmetric projected-primary lower bound:**
For every `r, Δ, p, k₀, m ∈ ℕ` (`n = 2^{r + 1}`) satisfying `1 ≤ p`, `1 ≤ k₀`, `1 ≤ m`,
`4 k₀ ≤ n`, `4 k₀ (p m + 2) ≤ n`, and `16 p · 3^{2 p Δ + 1} ≤ n`, every `(Sym_n × Sym_n)`-
symmetric projected-primary-linear refutation `C` of `bijTraceAxiom r` over `ℚ` of depth `≤ Δ`
(with no multilinearity or semantic degree restriction) has gate size at least
`min (k₀!) (m^p)`. -/
theorem bijTrace_bounded_depth_sym_projected_lower_bound
    {r Δ p k₀ m : ℕ}
    (hp : 1 ≤ p) (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m)
    (hBochert : 4 * k₀ ≤ dimN r)
    (hBoot : 4 * k₀ * (p * m + 2) ≤ dimN r)
    (hBall : 16 * p * 3 ^ (2 * p * Δ + 1) ≤ dimN r)
    (C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ)
    (hC : IsSymProjectedPrimaryRefutation (bijTraceAxiom r) .trace
      (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C)
    (hdepth : circuitDepth C ≤ Δ) :
    min (Nat.factorial k₀) (m ^ p) ≤ C.size :=
  bijTrace_bounded_depth_sym_projected_lower_bound_proof
    hp hk₀ hm hBochert hBoot hBall C hC hdepth

/-- **Explicit `n^{Ω(log n / Δ)}` size lower bound for bounded-depth `(Sym_n × Sym_n)`-symmetric
`IPS_LIN'` up to depth `Δ ≤ r / 24 = Θ(log n)`:**
For every `r, Δ ∈ ℕ` (`n = 2^{r + 1}`) with `1 ≤ Δ` and `24 Δ ≤ r`, every `(Sym_n × Sym_n)`-
symmetric `IPS_LIN'` refutation `C` of `bijTraceAxiom r` over `ℚ` (having individual degree at
most `1` in each non-Boolean axiom placeholder, with arbitrary degree in `(U, V)` and Boolean
axiom placeholders, and no multilinearity or semantic degree restriction) of depth `≤ Δ` satisfies
`2^{(r / 3)(r / (8 Δ))} ≤ C.size`. -/
theorem bijTrace_bounded_depth_sym_ips_lin1_quasipoly_lower_bound
    {r Δ : ℕ} (hΔ : 1 ≤ Δ) (hr : 24 * Δ ≤ r)
    (C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ)
    (hC : IsSymIPSLIN1Refutation (bijTraceAxiom r) BijTraceAxiomIdx.isBool
      (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C)
    (hdepth : circuitDepth C ≤ Δ) :
    2 ^ ((r / 3) * (r / (8 * Δ))) ≤ C.size := by
  let p : ℕ := r / (8 * Δ)
  let s : ℕ := r / 3
  let k₀ : ℕ := 2 ^ s
  let m : ℕ := 2 ^ s
  have hr24 : 24 ≤ r := by omega
  have hp : 1 ≤ p :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 8 * Δ)).mpr (by omega)
  have hp_mul : p * (8 * Δ) ≤ r := Nat.div_mul_le_self r (8 * Δ)
  have hp8 : p * 8 ≤ r :=
    le_trans (Nat.mul_le_mul_left p (by omega : 8 ≤ 8 * Δ)) hp_mul
  have hk₀ : 1 ≤ k₀ := Nat.one_le_pow s 2 (by decide)
  have hm : 1 ≤ m := hk₀
  have hBall : 16 * p * 3 ^ (2 * p * Δ + 1) ≤ dimN r := by
    let PD : ℕ := p * Δ
    have hPD8 : 8 * PD ≤ r := by
      have hEq : 8 * PD = p * (8 * Δ) := by dsimp only [PD]; ring
      omega
    have h34 : 3 ^ (2 * PD + 1) ≤ 2 ^ (2 * (2 * PD + 1)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
    have hp2 : p ≤ 2 ^ p := le_of_lt (nat_lt_two_pow p)
    have h16p : 16 * p ≤ 2 ^ 4 * 2 ^ p := Nat.mul_le_mul_left 16 hp2
    have hprod : 16 * p * 3 ^ (2 * PD + 1) ≤ 2 ^ (4 + p + 2 * (2 * PD + 1)) := by
      calc 16 * p * 3 ^ (2 * PD + 1)
          ≤ (2 ^ 4 * 2 ^ p) * 2 ^ (2 * (2 * PD + 1)) := Nat.mul_le_mul h16p h34
        _ = 2 ^ (4 + p + 2 * (2 * PD + 1)) := by simp only [pow_add]
    have hexp : 4 + p + 2 * (2 * PD + 1) ≤ r + 1 := by omega
    have hexp_assoc : 2 * p * Δ + 1 = 2 * PD + 1 := by dsimp only [PD]; ring
    rw [hexp_assoc]
    exact le_trans hprod (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp)
  have hBoot : 4 * k₀ * (p * m + 2) ≤ dimN r := by
    have hpm : p * m + 2 ≤ 2 ^ (p + 2) * 2 ^ s := by
      have hp2 : p + 2 ≤ 2 ^ (p + 2) := le_of_lt (nat_lt_two_pow (p + 2))
      have h1 : p * 2 ^ s + 2 ≤ (p + 2) * 2 ^ s := by
        have := hk₀; dsimp only [k₀] at this; nlinarith
      exact le_trans h1 (Nat.mul_le_mul_right (2 ^ s) hp2)
    have hprod : 4 * k₀ * (p * m + 2) ≤ 2 ^ (2 + s + ((p + 2) + s)) := by
      calc 4 * k₀ * (p * m + 2)
          ≤ (2 ^ 2 * 2 ^ s) * (2 ^ (p + 2) * 2 ^ s) := Nat.mul_le_mul_left (4 * k₀) hpm
        _ = 2 ^ (2 + s + ((p + 2) + s)) := by simp only [pow_add]
    have hexp : 2 + s + ((p + 2) + s) ≤ r + 1 := by omega
    exact le_trans hprod (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp)
  have hBochert : 4 * k₀ ≤ dimN r := by
    have h1 : 4 * k₀ * 1 ≤ 4 * k₀ * (p * m + 2) :=
      Nat.mul_le_mul_left (4 * k₀) (by omega)
    simpa using le_trans h1 hBoot
  have hlow :=
    bijTrace_bounded_depth_sym_projected_lower_bound
      hp hk₀ hm hBochert hBoot hBall C
      (hC.toProjectedPrimary (fun _ => rfl) rfl) hdepth
  have hmp_eq : 2 ^ (s * p) ≤ m ^ p := by
    dsimp only [m]
    rw [← pow_mul]
  have hk_ge : 2 ^ (s * p) ≤ Nat.factorial k₀ := by
    let M : ℕ := 2 ^ (s - 1)
    have hs8 : 8 ≤ s := by omega
    have h2M : M + M = k₀ := by
      have hs1 : s = (s - 1) + 1 := by omega
      dsimp only [k₀, M]
      nth_rw 3 [hs1]
      rw [pow_succ]
      omega
    have hfac : M ^ M ≤ Nat.factorial k₀ := by
      rw [← h2M]
      exact pow_le_factorial_add M M
    have hMM : M ^ M = 2 ^ ((s - 1) * 2 ^ (s - 1)) := by
      dsimp only [M]
      rw [← pow_mul]
    have h2s_pow : 2 * s ≤ 2 ^ (s - 1) := by
      have h3 := two_mul_add_two_le_two_pow (s - 1) (by omega)
      omega
    have hps : p ≤ s := by omega
    have hexp_le : s * p ≤ (s - 1) * 2 ^ (s - 1) := by
      have hs_le : s ≤ 2 * (s - 1) := by omega
      nlinarith
    have hpow_le : 2 ^ (s * p) ≤ M ^ M := by
      rw [hMM]
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp_le
    exact le_trans hpow_le hfac
  exact le_trans (le_min hk_ge hmp_eq) hlow

/-- **Depth separation for symmetric linear Ideal Proof Systems (`sym-IPS_LIN` and `sym-IPS_LIN'`):**
1. Every `bijTraceAxiom r` (`n = 2^{r + 1}`) admits an explicit `(Sym_n × Sym_n)`-symmetric
   `y`-linear IPS (`sym-IPS_LIN`) refutation over `ℚ` of depth `≤ 12 r + 32` (`O(log n)`) and
   gate size `≤ 64 (r + 2) n^6` (`O(n^6 log n)`).
2. For every fixed depth bound `Δ ≥ 1` and every polynomial exponent `c ∈ ℕ`, for all
   sufficiently large `r`, every `(Sym_n × Sym_n)`-symmetric `IPS_LIN'` refutation—and in
   particular every `(Sym_n × Sym_n)`-symmetric `IPS_LIN` refutation—of `bijTraceAxiom r` of
   depth `≤ Δ` requires gate size strictly greater than `n^c`. -/
theorem bounded_depth_sym_ips_separation :
    (∀ r : ℕ,
      ∃ C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ,
        IsSymLinearIPSRefutation (bijTraceAxiom r)
          (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C ∧
        circuitDepth C ≤ 12 * r + 32 ∧
        C.size ≤ 64 * (r + 2) * (dimN r) ^ 6) ∧
    (∀ (Δ : ℕ), 1 ≤ Δ → ∀ c : ℕ,
      ∃ r₀ : ℕ, ∀ r ≥ r₀,
        (∀ C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ,
          IsSymIPSLIN1Refutation (bijTraceAxiom r) BijTraceAxiomIdx.isBool
            (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C →
          circuitDepth C ≤ Δ →
          (dimN r) ^ c < C.size) ∧
        (∀ C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ,
          IsSymLinearIPSRefutation (bijTraceAxiom r)
            (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C →
          circuitDepth C ≤ Δ →
          (dimN r) ^ c < C.size)) := by
  refine ⟨bijTrace_log_depth_sym_ips_lin_upper_bound, ?_⟩
  intro Δ hΔ c
  refine ⟨96 * Δ * (c + 2), fun r hr => ?_⟩
  have hr24 : 24 * Δ ≤ r := by nlinarith
  have hmain :
      ∀ C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ,
        IsSymIPSLIN1Refutation (bijTraceAxiom r) BijTraceAxiomIdx.isBool
          (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C →
        circuitDepth C ≤ Δ →
        (dimN r) ^ c < C.size := by
    intro C hC hdepth
    have hq := bijTrace_bounded_depth_sym_ips_lin1_quasipoly_lower_bound hΔ hr24 C hC hdepth
    have hp_ge : 12 * (c + 2) ≤ r / (8 * Δ) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 8 * Δ)).mpr (by nlinarith)
    have hr3_pos : 1 ≤ r / 3 := by
      have : 24 ≤ r := by nlinarith
      omega
    have hexp : (r + 1) * c < (r / 3) * (r / (8 * Δ)) := by
      have hr_bound : r + 1 ≤ 3 * (r / 3) + 3 := by omega
      nlinarith
    have hlt : (dimN r) ^ c < 2 ^ ((r / 3) * (r / (8 * Δ))) := by
      dsimp only [dimN]
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) hexp
    exact lt_of_lt_of_le hlt hq
  exact ⟨hmain, fun C hC hdepth => hmain C (IsSymLinearIPSRefutation.toIPSLIN1 hC) hdepth⟩

end TruthMines.BoundedDepthSymmetricIPS
