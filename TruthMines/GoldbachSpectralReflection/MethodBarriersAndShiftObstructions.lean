import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.GoldbachSpectralReflection.Defs

/-!
# Formal Analysis and Refutation of the Qazaqzeh–Rawashdeh Antidiagonal Shift Proof (`arXiv:2611.09007v1`)

Establishes an exact formal analysis and three-level refutation of the elementary antidiagonal
shift strategy proposed in K. Qazaqzeh and A. Rawashdeh, *"An Elementary Proof of the Binary
Goldbach Conjecture"* (`arXiv:2611.09007v1`):

1. **Exact Marginals, `π(2x - 3)` Off-by-One Discrepancy, and Boundary-Inclusive Shift Law**:
   * `qr_lemma_marginal_identities` and `qr_lemma24_primeCounting_off_by_one`: proves the true
     antidiagonal marginal equations for any predicate `P`, and shows that on `Nat.Prime` (`x ≥ 3`),
     `G(2x) + H(2x) + 1 = π(2x - 3)` (`primeCountingUpTo (2 * x - 3)`) because `2` is prime but
     excluded from the odd antidiagonal `I_{2x}`.
   * `qr_exact_shift_identity_with_boundary`: proves the exact universal shift transition equation
     `H_P(2n + 2) + R_3(n, P) + R_4(n, P) = H_P(2n - 2) + R_1(n, P) + R_2(n, P) + B(n, P)` for
     every `n ≥ 3` and `P : ℕ → Prop`, pairing the cross-class interior transitions `(¬P, P, P, ¬P)`
     and `(P, ¬P, ¬P, P)` via the involution `u ↦ 2n - 2 - u` and isolating the omitted endpoint
     boundary contribution `B(n, P) = qrBoundaryH n P` from `(3, 2n - 1)` and `(2n - 1, 3)`.

2. **Direct Unconditional Refutations on the True Prime Predicate `Nat.Prime`**:
   * `qr_unadjusted_shift_equation_fails_on_primes`: along every `n = 3k + 2` (`k ≥ 1`),
     `2n - 1 = 3(2k + 1)` is composite so `qrBoundaryH n Nat.Prime = 1`, falsifying the paper's
     unadjusted page-5 identity `H(2n + 2) = H(2n - 2) + R_1 + R_2 - R_3 - R_4` directly on
     `Nat.Prime`.
   * `qr_simultaneous_prime_failure_at_14`: at `n = 14` (`2n = 28`), `B = 1 ≠ 0`,
     `R_1 = 1 ≠ 0 = R_2`, and `R_3 = 3 ≠ 0 = R_4` fail simultaneously on `Nat.Prime`.
   * `qrShiftR2_unbounded_on_primes` and `qrShiftR4_unbounded_on_primes`: using Dirichlet's theorem
     on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`), proves that on
     `Nat.Prime`, `R_1(105m + 5) = 0` for all `m ≥ 1` while `R_2(105m + 5)` grows without bound,
     and `R_3(105m + 4) = 0` for all `m ≥ 1` while `R_4(105m + 4)` grows without bound.

3. **Full Inductive-Step Countermodel (`QRInductiveStepHypotheses` Satisfied While `G(2n + 2) = 0`)**:
   * `qr_inductive_step_countermodel` and
     `qr_inductive_step_fails_for_arbitrary_goldbach_multiplicity`: for every prescribed Goldbach
     pair multiplicity `2 * g` (`g ≥ 1`) and arbitrarily large `m` (`n = 105m + 3`), constructs an
     explicit odd set `S = qrCountermodelSet m g` satisfying **every** premise of the paper's
     inductive step (`QRInductiveStepHypotheses n g (· ∈ S)`: exact true odd-prime marginals,
     Lemma 2.4 Eqs. (2)–(3), Eq. (5) sub-half density `2 * π_odd < x - 2` across all three levels,
     strong inductive hypotheses `G_S(2n - 2) = 2g > 0` and `G_S(2n) = 2g > 0`, and Case 1 shift
     vanishing `R_1 = 0` and `R_3 = 0`), while `R_2(n, S) = 2g` drives `H_S(2n + 2)` up to the full
     marginal `oddPrimeMarginal (2n + 2)` and collapses `G_S(2n + 2) = 0`.
-/

set_option autoImplicit false

namespace TruthMines.GoldbachSpectralReflection

/-! ## Section 1: Antidiagonal Marginals, `π(2x - 3)` Off-by-One, and Exact Shift Law -/

/-- Exact parameterization of `oddAntidiagonalFirsts (2 * x)` as `{2 * j + 3 : j < x - 2}` for
every `x ≥ 2`. -/
theorem oddAntidiagonalFirsts_eq_image_range {x : ℕ} (hx : 2 ≤ x) :
    oddAntidiagonalFirsts (2 * x) = (Finset.range (x - 2)).image (fun j => 2 * j + 3) := by
  ext u
  simp only [oddAntidiagonalFirsts, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hu_lo, hu_hi⟩, ⟨k, rfl⟩⟩
    refine ⟨k - 1, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨j + 1, by omega⟩⟩

/-- Exact cardinality `(oddAntidiagonalFirsts (2 * x)).card = x - 2` for every `x ≥ 2`. -/
theorem oddAntidiagonalFirsts_card {x : ℕ} (hx : 2 ≤ x) :
    (oddAntidiagonalFirsts (2 * x)).card = x - 2 := by
  rw [oddAntidiagonalFirsts_eq_image_range hx,
    Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]

/-- Additive reflection `u ↦ 2 * x - u` maps `oddAntidiagonalFirsts (2 * x)` into itself. -/
theorem sub_mem_oddAntidiagonalFirsts {x u : ℕ} (hu : u ∈ oddAntidiagonalFirsts (2 * x)) :
    2 * x - u ∈ oddAntidiagonalFirsts (2 * x) := by
  rcases Finset.mem_filter.mp hu with ⟨huIcc, ⟨k, rfl⟩⟩
  rcases Finset.mem_Icc.mp huIcc with ⟨hu_lo, hu_hi⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨x - k - 1, by omega⟩⟩

/-- Additive reflection `u ↦ 2 * n - 2 - u` maps `oddAdjacentFirsts n` into itself. -/
theorem sub_mem_oddAdjacentFirsts {n u : ℕ} (hu : u ∈ oddAdjacentFirsts n) :
    2 * n - 2 - u ∈ oddAdjacentFirsts n := by
  rcases Finset.mem_filter.mp hu with ⟨huIcc, ⟨k, rfl⟩⟩
  rcases Finset.mem_Icc.mp huIcc with ⟨hu_lo, hu_hi⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨n - k - 2, by omega⟩⟩

/-- Elementary filter partition `F.card = (F.filter Q).card + (F.filter (fun u => ¬ Q u)).card`. -/
private theorem card_eq_filter_add_filter_not (F : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    F.card = (F.filter Q).card + (F.filter (fun u => ¬ Q u)).card := by
  have hdisj : Disjoint (F.filter Q) (F.filter (fun u => ¬ Q u)) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h2 h1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext u
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hq : Q u <;> tauto

/-- Symmetry `H_P(2x) = K_P(2x)` on the ordered odd antidiagonal `I_{2x}` under `u ↦ 2x - u`. -/
theorem qrPairCountH_eq_qrPairCountK (x : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    qrPairCountH (2 * x) P = qrPairCountK (2 * x) P := by
  unfold qrPairCountH qrPairCountK
  refine Finset.card_bij (fun u _ => 2 * x - u) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huA, huP, hmu_not⟩
    have hu_hi : u ≤ 2 * x - 3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp huA).1).2
    have hsub : 2 * x - (2 * x - u) = u := by omega
    exact Finset.mem_filter.mpr ⟨sub_mem_oddAntidiagonalFirsts huA, hmu_not, by rwa [hsub]⟩
  · intro a ha b hb hab
    have ha_hi : a ≤ 2 * x - 3 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hb_hi : b ≤ 2 * x - 3 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
    omega
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvA, hv_not, hmvP⟩
    have hv_hi : v ≤ 2 * x - 3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hvA).1).2
    have hsub : 2 * x - (2 * x - v) = v := by omega
    refine ⟨2 * x - v,
      Finset.mem_filter.mpr ⟨sub_mem_oddAntidiagonalFirsts hvA, hmvP, by rwa [hsub]⟩, hsub⟩

/-- **Exact Antidiagonal Marginal Identities (Corrected Lemma 2.4 of `arXiv:2611.09007v1`)**:
For every `x ≥ 2` and decidable predicate `P : ℕ → Prop`,
`G_P(2x) + H_P(2x) = |{u ∈ I_{2x} : P u}|` and
`D_P(2x) + K_P(2x) = (x - 2) - |{u ∈ I_{2x} : P u}|`. -/
theorem qr_lemma_marginal_identities {x : ℕ} (hx : 2 ≤ x) (P : ℕ → Prop) [DecidablePred P] :
    qrPairCountG (2 * x) P + qrPairCountH (2 * x) P =
      ((oddAntidiagonalFirsts (2 * x)).filter P).card ∧
    qrPairCountD (2 * x) P + qrPairCountK (2 * x) P =
      (x - 2) - ((oddAntidiagonalFirsts (2 * x)).filter P).card := by
  have hGH :
      qrPairCountG (2 * x) P + qrPairCountH (2 * x) P =
        ((oddAntidiagonalFirsts (2 * x)).filter P).card := by
    unfold qrPairCountG qrPairCountH
    have hsplit :=
      card_eq_filter_add_filter_not ((oddAntidiagonalFirsts (2 * x)).filter P)
        (fun u => P (2 * x - u))
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    exact hsplit.symm
  have hDK :
      qrPairCountD (2 * x) P + qrPairCountK (2 * x) P =
        ((oddAntidiagonalFirsts (2 * x)).filter (fun u => ¬ P u)).card := by
    unfold qrPairCountD qrPairCountK
    have hsplit :=
      card_eq_filter_add_filter_not ((oddAntidiagonalFirsts (2 * x)).filter (fun u => ¬ P u))
        (fun u => ¬ P (2 * x - u))
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have hnn :
        (oddAntidiagonalFirsts (2 * x)).filter (fun u => ¬ P u ∧ ¬ ¬ P (2 * x - u)) =
          (oddAntidiagonalFirsts (2 * x)).filter (fun u => ¬ P u ∧ P (2 * x - u)) := by
      ext u
      simp only [Finset.mem_filter, not_not]
    rw [hnn] at hsplit
    exact hsplit.symm
  have htot := card_eq_filter_add_filter_not (oddAntidiagonalFirsts (2 * x)) P
  rw [oddAntidiagonalFirsts_card hx] at htot
  exact ⟨hGH, by omega⟩

/-- Exact relation `oddPrimeMarginal (2 * x) + 1 = primeCountingUpTo (2 * x - 3)` for every `x ≥ 3`:
`π(2x - 3)` includes the even prime `2`, whereas the odd antidiagonal `I_{2x}` contains only odd
integers `≥ 3`. -/
theorem oddPrimeMarginal_add_one_eq_primeCountingUpTo {x : ℕ} (hx : 3 ≤ x) :
    oddPrimeMarginal (2 * x) + 1 = primeCountingUpTo (2 * x - 3) := by
  unfold oddPrimeMarginal primeCountingUpTo
  have h2_not_mem : 2 ∉ (oddAntidiagonalFirsts (2 * x)).filter Nat.Prime := by
    simp only [oddAntidiagonalFirsts, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hset :
      (Finset.Icc 1 (2 * x - 3)).filter Nat.Prime =
        insert 2 ((oddAntidiagonalFirsts (2 * x)).filter Nat.Prime) := by
    ext p
    simp only [oddAntidiagonalFirsts, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨_, hp_hi⟩, hpr⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · have hp_ge2 : 2 ≤ p := hpr.two_le
        exact Or.inr ⟨⟨⟨by omega, hp_hi⟩, hpr.odd_of_ne_two hp2⟩, hpr⟩
    · rintro (rfl | ⟨⟨⟨hp_lo, hp_hi⟩, _⟩, hpr⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hp_hi⟩, hpr⟩
  rw [hset, Finset.card_insert_of_notMem h2_not_mem]

/-- **Lemma 2.4 Off-by-One Discrepancy on `Nat.Prime` (`arXiv:2611.09007v1`, p. 4, Eq. (2))**:
For every `x ≥ 3`, `G(2x) + H(2x) + 1 = π(2x - 3)` (`primeCountingUpTo (2 * x - 3)`), so
writing `G(2x) + H(2x) = π(2x - 3)` overcounts the odd-prime antidiagonal marginal by `1`. -/
theorem qr_lemma24_primeCounting_off_by_one {x : ℕ} (hx : 3 ≤ x) :
    qrPairCountG (2 * x) Nat.Prime + qrPairCountH (2 * x) Nat.Prime + 1 =
      primeCountingUpTo (2 * x - 3) := by
  rw [(qr_lemma_marginal_identities (by omega : 2 ≤ x) Nat.Prime).1]
  exact oddPrimeMarginal_add_one_eq_primeCountingUpTo hx

/-- **Exact Universal Shift Equation Including the Omitted Boundary Term**:
For every `n ≥ 3` and decidable predicate `P : ℕ → Prop`,
`H_P(2n + 2) + R_3(n, P) + R_4(n, P) = H_P(2n - 2) + R_1(n, P) + R_2(n, P) + B(n, P)`,
where `B(n, P) = qrBoundaryH n P` records the contribution of the two endpoint pairs `(3, 2n - 1)`
and `(2n - 1, 3)` of `I_{2n + 2}` outside the image of `ψ(u, 2n - u) = (u + 2, 2n - u)`. -/
theorem qr_exact_shift_identity_with_boundary {n : ℕ} (hn : 3 ≤ n)
    (P : ℕ → Prop) [DecidablePred P] :
    qrPairCountH (2 * (n + 1)) P + qrShiftR3 n P + qrShiftR4 n P =
      qrPairCountH (2 * (n - 1)) P + qrShiftR1 n P + qrShiftR2 n P + qrBoundaryH n P := by
  let A := oddAdjacentFirsts n
  -- Step 1: Identify `H_P(2(n - 1))` with the `τ`-pullback on `A`.
  have hH_prev :
      qrPairCountH (2 * (n - 1)) P =
        (A.filter (fun u => P u ∧ ¬ P (2 * n - 2 - u))).card := by
    unfold qrPairCountH
    congr 1
    ext u
    simp only [A, oddAntidiagonalFirsts, oddAdjacentFirsts, Finset.mem_filter, Finset.mem_Icc]
    have h1 : 2 * (n - 1) - 3 = 2 * n - 5 := by omega
    have h2 : 2 * (n - 1) - u = 2 * n - 2 - u := by omega
    rw [h1, h2]
  -- Step 2: Split `H_P(2(n + 1))` into the omitted boundary `{3, 2n - 1}` and the `ψ`-image of `A`.
  have hH_next :
      qrPairCountH (2 * (n + 1)) P =
        qrBoundaryH n P + (A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).card := by
    unfold qrPairCountH
    let S_bd := ({3, 2 * n - 1} : Finset ℕ).filter (fun w => P w ∧ ¬ P (2 * (n + 1) - w))
    let S_int := (A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).image (· + 2)
    have hdisj : Disjoint S_bd S_int := by
      rw [Finset.disjoint_left]
      intro w hw_bd hw_int
      rcases Finset.mem_image.mp hw_int with ⟨u, hu, rfl⟩
      have huIcc : u ∈ Finset.Icc 3 (2 * n - 5) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      rcases Finset.mem_Icc.mp huIcc with ⟨hu_lo, hu_hi⟩
      have hw_cases : u + 2 = 3 ∨ u + 2 = 2 * n - 1 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hw_bd).1
      omega
    have hunion :
        (oddAntidiagonalFirsts (2 * (n + 1))).filter (fun w => P w ∧ ¬ P (2 * (n + 1) - w)) =
          S_bd ∪ S_int := by
      ext w
      simp only [S_bd, S_int, A, oddAntidiagonalFirsts, oddAdjacentFirsts, Finset.mem_union,
        Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hw_lo, hw_hi⟩, hw_odd⟩, hwP, hmwP⟩
        by_cases hbd : w = 3 ∨ w = 2 * n - 1
        · exact Or.inl ⟨hbd, hwP, hmwP⟩
        · have hw_ne3 : w ≠ 3 := fun h => hbd (Or.inl h)
          have hw_ne_top : w ≠ 2 * n - 1 := fun h => hbd (Or.inr h)
          rcases hw_odd with ⟨k, rfl⟩
          have hk1 : 2 * k - 1 + 2 = 2 * k + 1 := by omega
          have hk2 : 2 * n - (2 * k - 1) = 2 * (n + 1) - (2 * k + 1) := by omega
          refine Or.inr ⟨2 * k - 1, ⟨⟨⟨by omega, by omega⟩, ⟨k - 1, by omega⟩⟩, ?_, ?_⟩, hk1⟩
          · rwa [hk1]
          · rwa [hk2]
      · rintro (⟨rfl | rfl, hwP, hmwP⟩ | ⟨u, ⟨⟨⟨hu_lo, hu_hi⟩, ⟨k, rfl⟩⟩, hu2P, hmuP⟩, rfl⟩)
        · exact ⟨⟨⟨le_rfl, by omega⟩, ⟨1, rfl⟩⟩, hwP, hmwP⟩
        · exact ⟨⟨⟨by omega, by omega⟩, ⟨n - 1, by omega⟩⟩, hwP, hmwP⟩
        · have hu_eq : 2 * (n + 1) - (2 * k + 1 + 2) = 2 * n - (2 * k + 1) := by omega
          refine ⟨⟨⟨by omega, by omega⟩, ⟨k + 1, by omega⟩⟩, hu2P, ?_⟩
          rwa [hu_eq]
    have hbd_card : S_bd.card = qrBoundaryH n P := by
      have hsub3 : 2 * (n + 1) - 3 = 2 * n - 1 := by omega
      have hsub_hi : 2 * (n + 1) - (2 * n - 1) = 3 := by omega
      dsimp only [S_bd, qrBoundaryH]
      rw [Finset.filter_insert, Finset.filter_singleton, hsub3, hsub_hi]
      split_ifs with h1 h2
      · exact False.elim (h1.2 h2.1)
      · rfl
      · rfl
      · rfl
    have hint_card :
        S_int.card = (A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).card :=
      Finset.card_image_of_injective _ (fun a b hab => by omega)
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbd_card, hint_card]
  -- Step 3: Partition the two interior filters into 4 boolean classes each and match cross-terms.
  let stayH :=
    (A.filter (fun u => P u ∧ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u))).card
  let crossPlus :=
    (A.filter (fun u => ¬ P u ∧ P (u + 2) ∧ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u))).card
  let crossMinus :=
    (A.filter (fun u => P u ∧ ¬ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ P (2 * n - u))).card
  have hsplit_next :
      (A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).card =
        qrShiftR1 n P + stayH + crossPlus + qrShiftR2 n P := by
    have s1 := card_eq_filter_add_filter_not
      (A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))) P
    have s2 := card_eq_filter_add_filter_not
      ((A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).filter P)
      (fun u => P (2 * n - 2 - u))
    have s3 := card_eq_filter_add_filter_not
      ((A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).filter (fun u => ¬ P u))
      (fun u => P (2 * n - 2 - u))
    have e1 :
        ((A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).filter P).filter
          (fun u => P (2 * n - 2 - u)) =
          A.filter (fun u => P u ∧ P (u + 2) ∧ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u)) := by
      ext u; simp only [Finset.mem_filter]; tauto
    have e2 :
        ((A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).filter P).filter
          (fun u => ¬ P (2 * n - 2 - u)) =
          A.filter (fun u => P u ∧ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u)) := by
      ext u; simp only [Finset.mem_filter]; tauto
    have e3 :
        ((A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).filter (fun u => ¬ P u)).filter
          (fun u => P (2 * n - 2 - u)) =
          A.filter (fun u => ¬ P u ∧ P (u + 2) ∧ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u)) := by
      ext u; simp only [Finset.mem_filter]; tauto
    have e4 :
        ((A.filter (fun u => P (u + 2) ∧ ¬ P (2 * n - u))).filter (fun u => ¬ P u)).filter
          (fun u => ¬ P (2 * n - 2 - u)) =
          A.filter (fun u => ¬ P u ∧ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u)) := by
      ext u; simp only [Finset.mem_filter]; tauto
    rw [e1, e2] at s2
    rw [e3, e4] at s3
    dsimp only [qrShiftR1, qrShiftR2, stayH, crossPlus, A] at *
    omega
  have hsplit_prev :
      (A.filter (fun u => P u ∧ ¬ P (2 * n - 2 - u))).card =
        qrShiftR3 n P + stayH + crossMinus + qrShiftR4 n P := by
    have s1 := card_eq_filter_add_filter_not
      (A.filter (fun u => P u ∧ ¬ P (2 * n - 2 - u))) (fun u => P (u + 2))
    have s2 := card_eq_filter_add_filter_not
      ((A.filter (fun u => P u ∧ ¬ P (2 * n - 2 - u))).filter (fun u => P (u + 2)))
      (fun u => P (2 * n - u))
    have s3 := card_eq_filter_add_filter_not
      ((A.filter (fun u => P u ∧ ¬ P (2 * n - 2 - u))).filter (fun u => ¬ P (u + 2)))
      (fun u => P (2 * n - u))
    have e1 :
        ((A.filter (fun u => P u ∧ ¬ P (2 * n - 2 - u))).filter (fun u => P (u + 2))).filter
          (fun u => P (2 * n - u)) =
          A.filter (fun u => P u ∧ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ P (2 * n - u)) := by
      ext u; simp only [Finset.mem_filter]; tauto
    have e2 :
        ((A.filter (fun u => P u ∧ ¬ P (2 * n - 2 - u))).filter (fun u => P (u + 2))).filter
          (fun u => ¬ P (2 * n - u)) =
          A.filter (fun u => P u ∧ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u)) := by
      ext u; simp only [Finset.mem_filter]; tauto
    have e3 :
        ((A.filter (fun u => P u ∧ ¬ P (2 * n - 2 - u))).filter (fun u => ¬ P (u + 2))).filter
          (fun u => P (2 * n - u)) =
          A.filter (fun u => P u ∧ ¬ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ P (2 * n - u)) := by
      ext u; simp only [Finset.mem_filter]; tauto
    have e4 :
        ((A.filter (fun u => P u ∧ ¬ P (2 * n - 2 - u))).filter (fun u => ¬ P (u + 2))).filter
          (fun u => ¬ P (2 * n - u)) =
          A.filter (fun u => P u ∧ ¬ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u)) := by
      ext u; simp only [Finset.mem_filter]; tauto
    rw [e1, e2] at s2
    rw [e3, e4] at s3
    dsimp only [qrShiftR3, qrShiftR4, stayH, crossMinus, A] at *
    omega
  have hcross_eq : crossPlus = crossMinus := by
    dsimp only [crossPlus, crossMinus]
    refine Finset.card_bij (fun u _ => 2 * n - 2 - u) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huA, hnot_u, hu2, hmu2, hnot_mu⟩
      have hu_hi : u ≤ 2 * n - 5 := (Finset.mem_Icc.mp (Finset.mem_filter.mp huA).1).2
      have eq1 : (2 * n - 2 - u) + 2 = 2 * n - u := by omega
      have eq2 : 2 * n - 2 - (2 * n - 2 - u) = u := by omega
      have eq3 : 2 * n - (2 * n - 2 - u) = u + 2 := by omega
      refine Finset.mem_filter.mpr ⟨sub_mem_oddAdjacentFirsts huA, hmu2, ?_, ?_, ?_⟩
      · rwa [eq1]
      · rwa [eq2]
      · rwa [eq3]
    · intro a ha b hb hab
      have ha_hi : a ≤ 2 * n - 5 :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
      have hb_hi : b ≤ 2 * n - 5 :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
      omega
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvA, hvP, hnot_v2, hnot_mv2, hmvP⟩
      have hv_hi : v ≤ 2 * n - 5 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hvA).1).2
      have eq1 : (2 * n - 2 - v) + 2 = 2 * n - v := by omega
      have eq2 : 2 * n - 2 - (2 * n - 2 - v) = v := by omega
      have eq3 : 2 * n - (2 * n - 2 - v) = v + 2 := by omega
      refine ⟨2 * n - 2 - v,
        Finset.mem_filter.mpr ⟨sub_mem_oddAdjacentFirsts hvA, hnot_mv2, ?_, ?_, ?_⟩, eq2⟩
      · rwa [eq1]
      · rwa [eq2]
      · rwa [eq3]
  omega

/-! ## Section 2: Direct Unconditional Refutations on the True Primes `Nat.Prime` -/

/-- **Unadjusted Shift Identity Fails Infinitely Often on `Nat.Prime`**:
For every `k ≥ 1`, let `n = 3 * k + 2`. Because `2n - 1 = 3(2k + 1)` is composite while `3` is
prime, `qrBoundaryH n Nat.Prime = 1`, so the unadjusted shift equation
`H(2n + 2) = H(2n - 2) + R_1 + R_2 - R_3 - R_4` displayed on page 5 of `arXiv:2611.09007v1` fails
directly on `Nat.Prime`. -/
theorem qr_unadjusted_shift_equation_fails_on_primes {k : ℕ} (hk : 1 ≤ k) :
    let n := 3 * k + 2
    qrBoundaryH n Nat.Prime = 1 ∧
    (qrPairCountH (2 * (n + 1)) Nat.Prime : ℤ) ≠
      (qrPairCountH (2 * (n - 1)) Nat.Prime : ℤ) +
        (qrShiftR1 n Nat.Prime : ℤ) + (qrShiftR2 n Nat.Prime : ℤ) -
        (qrShiftR3 n Nat.Prime : ℤ) - (qrShiftR4 n Nat.Prime : ℤ) := by
  intro n
  have hn : 3 ≤ n := by omega
  have hnot_pr : ¬ Nat.Prime (2 * n - 1) := by
    intro hpr
    have hdvd : 3 ∣ (2 * n - 1) := ⟨2 * k + 1, by omega⟩
    rcases hpr.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
  have hpr3 : Nat.Prime 3 := Nat.prime_three
  have hbd : qrBoundaryH n Nat.Prime = 1 := by
    unfold qrBoundaryH
    simp [hpr3, hnot_pr]
  have hexact := qr_exact_shift_identity_with_boundary hn Nat.Prime
  rw [hbd] at hexact
  exact ⟨hbd, by omega⟩

/-- **Simultaneous Failure of `B = 0`, `R_1 = R_2`, and `R_3 = R_4` on `Nat.Prime` at `2n = 28`**:
At `n = 14` (`2n = 28`), `qrBoundaryH 14 Nat.Prime = 1`, `qrShiftR1 14 Nat.Prime = 1 ≠ 0 = qrShiftR2 14 Nat.Prime`,
and `qrShiftR3 14 Nat.Prime = 3 ≠ 0 = qrShiftR4 14 Nat.Prime`. -/
theorem qr_simultaneous_prime_failure_at_14 :
    qrBoundaryH 14 Nat.Prime = 1 ∧
    qrShiftR1 14 Nat.Prime = 1 ∧
    qrShiftR2 14 Nat.Prime = 0 ∧
    qrShiftR3 14 Nat.Prime = 3 ∧
    qrShiftR4 14 Nat.Prime = 0 := by
  decide

/-- Helper producing arbitrarily large finite sets of primes in a coprime residue class `a mod q`
via Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_modEq`). -/
private theorem exists_finset_primes_modEq {q a : ℕ} (hq : q ≠ 0) (hcop : a.Coprime q)
    (ha_lt : a < q) (k : ℕ) :
    ∃ T : Finset ℕ, T.card = k ∧ ∀ p ∈ T, Nat.Prime p ∧ a ≤ p ∧ p % q = a := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    rcases ih with ⟨T, hcard, hT⟩
    let M := max a (T.sup id)
    obtain ⟨p, hp_gt, hpr, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq M hq hcop
    have hp_not_mem : p ∉ T := by
      intro hmem
      have hle : p ≤ T.sup id := Finset.le_sup (f := id) hmem
      omega
    have hrem : p % q = a := by
      have hm : p % q = a % q := hmod
      rwa [Nat.mod_eq_of_lt ha_lt] at hm
    refine ⟨insert p T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not_mem, hcard]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact ⟨hpr, by omega, hrem⟩
      · exact hT x hxT

/-- Along `n = 105 * m + 5` (`m ≥ 1`), `qrShiftR1 n Nat.Prime = 0` identically: any twin-prime pair
`(u, u + 2)` with `u > 3` satisfies `u ≡ 2 (mod 3)`, forcing `3 ∣ (2n - 2 - u)` (with boundary
`u = 3` and `u = 2n - 5` divisible by `5`). -/
theorem qrShiftR1_zero_along_105m_add_5 {m : ℕ} (hm : 1 ≤ m) :
    qrShiftR1 (105 * m + 5) Nat.Prime = 0 := by
  set n := 105 * m + 5
  unfold qrShiftR1
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u huA
  rintro ⟨hpu, hpu2, hpmu2, _⟩
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp huA).1 with ⟨hu_lo, hu_hi⟩
  by_cases hu3 : u = 3
  · subst hu3
    have hdvd : 5 ∣ (2 * n - 2 - 3) := ⟨42 * m + 1, by omega⟩
    rcases hpmu2.eq_one_or_self_of_dvd 5 hdvd with h1 | hself <;> omega
  · have hu_mod0 : u % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ u := ⟨u / 3, by omega⟩
      rcases hpu.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
    have hu_mod1 : u % 3 ≠ 1 := by
      intro h1
      have hdvd : 3 ∣ (u + 2) := ⟨(u + 2) / 3, by omega⟩
      rcases hpu2.eq_one_or_self_of_dvd 3 hdvd with h1' | hself <;> omega
    have hdvd3 : 3 ∣ (2 * n - 2 - u) := ⟨(2 * n - 2 - u) / 3, by omega⟩
    rcases hpmu2.eq_one_or_self_of_dvd 3 hdvd3 with h1 | hself
    · omega
    · have hu_top : u = 210 * m + 5 := by omega
      have hdvd5 : 5 ∣ u := ⟨42 * m + 1, by omega⟩
      rcases hpu.eq_one_or_self_of_dvd 5 hdvd5 with h1' | hself' <;> omega

/-- **Unbounded Divergence of `R_2 - R_1` on `Nat.Prime` (Refuting `R_1 = R_2`)**:
For every `B : ℕ`, there exists `m ≥ 1` such that `qrShiftR1 (105 * m + 5) Nat.Prime = 0` while
`B < qrShiftR2 (105 * m + 5) Nat.Prime`. -/
theorem qrShiftR2_unbounded_on_primes (B : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧
      qrShiftR1 (105 * m + 5) Nat.Prime = 0 ∧
      B < qrShiftR2 (105 * m + 5) Nat.Prime := by
  obtain ⟨T, hT_card, hT⟩ :=
    exists_finset_primes_modEq (q := 210) (a := 17) (by decide) (by decide) (by decide) (B + 1)
  let m := T.sup id + 1
  have hm : 1 ≤ m := by omega
  refine ⟨m, hm, qrShiftR1_zero_along_105m_add_5 hm, ?_⟩
  set n := 105 * m + 5
  unfold qrShiftR2
  have hsub :
      T.image (fun p => p - 2) ⊆
        (oddAdjacentFirsts n).filter
          (fun u => ¬ Nat.Prime u ∧ Nat.Prime (u + 2) ∧
            ¬ Nat.Prime (2 * n - 2 - u) ∧ ¬ Nat.Prime (2 * n - u)) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpT, rfl⟩
    obtain ⟨hpr, hp17, hp_mod⟩ := hT p hpT
    have hp_le_sup : p ≤ T.sup id := Finset.le_sup (f := id) hpT
    have hp_lt_m : p < m := by omega
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact ⟨(p - 3) / 2, by omega⟩
    · intro hpu
      have hdvd : 3 ∣ (p - 2) := ⟨(p - 2) / 3, by omega⟩
      rcases hpu.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
    · have heq : p - 2 + 2 = p := by omega
      rwa [heq]
    · intro hpmu2
      have hdvd : 7 ∣ (2 * n - 2 - (p - 2)) := ⟨(2 * n - 2 - (p - 2)) / 7, by omega⟩
      rcases hpmu2.eq_one_or_self_of_dvd 7 hdvd with h1 | hself <;> omega
    · intro hpmu
      have hdvd : 5 ∣ (2 * n - (p - 2)) := ⟨(2 * n - (p - 2)) / 5, by omega⟩
      rcases hpmu.eq_one_or_self_of_dvd 5 hdvd with h1 | hself <;> omega
  have hinj_card : (T.image (fun p => p - 2)).card = B + 1 := by
    rw [Finset.card_image_of_injOn, hT_card]
    intro a ha b hb hab
    have ha17 : 17 ≤ a := (hT a ha).2.1
    have hb17 : 17 ≤ b := (hT b hb).2.1
    dsimp only at hab
    omega
  have hle := Finset.card_le_card hsub
  omega

/-- Along `n = 105 * m + 4` (`m ≥ 1`), `qrShiftR3 n Nat.Prime = 0` identically: any twin-prime pair
`(u, u + 2)` with `u > 3` satisfies `u ≡ 2 (mod 3)`, forcing `3 ∣ (2n - u)` (while `u = 3` gives
`5 ∣ (2n - 3)`). -/
theorem qrShiftR3_zero_along_105m_add_4 {m : ℕ} (hm : 1 ≤ m) :
    qrShiftR3 (105 * m + 4) Nat.Prime = 0 := by
  set n := 105 * m + 4
  unfold qrShiftR3
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u huA
  rintro ⟨hpu, hpu2, _, hpmu⟩
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp huA).1 with ⟨hu_lo, hu_hi⟩
  by_cases hu3 : u = 3
  · subst hu3
    have hdvd : 5 ∣ (2 * n - 3) := ⟨42 * m + 1, by omega⟩
    rcases hpmu.eq_one_or_self_of_dvd 5 hdvd with h1 | hself <;> omega
  · have hu_mod0 : u % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ u := ⟨u / 3, by omega⟩
      rcases hpu.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
    have hu_mod1 : u % 3 ≠ 1 := by
      intro h1
      have hdvd : 3 ∣ (u + 2) := ⟨(u + 2) / 3, by omega⟩
      rcases hpu2.eq_one_or_self_of_dvd 3 hdvd with h1' | hself <;> omega
    have hdvd3 : 3 ∣ (2 * n - u) := ⟨(2 * n - u) / 3, by omega⟩
    rcases hpmu.eq_one_or_self_of_dvd 3 hdvd3 with h1 | hself <;> omega

/-- **Unbounded Divergence of `R_4 - R_3` on `Nat.Prime` (Refuting `R_3 = R_4`)**:
For every `B : ℕ`, there exists `m ≥ 1` such that `qrShiftR3 (105 * m + 4) Nat.Prime = 0` while
`B < qrShiftR4 (105 * m + 4) Nat.Prime`. -/
theorem qrShiftR4_unbounded_on_primes (B : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧
      qrShiftR3 (105 * m + 4) Nat.Prime = 0 ∧
      B < qrShiftR4 (105 * m + 4) Nat.Prime := by
  obtain ⟨T, hT_card, hT⟩ :=
    exists_finset_primes_modEq (q := 210) (a := 13) (by decide) (by decide) (by decide) (B + 1)
  let m := T.sup id + 1
  have hm : 1 ≤ m := by omega
  refine ⟨m, hm, qrShiftR3_zero_along_105m_add_4 hm, ?_⟩
  set n := 105 * m + 4
  unfold qrShiftR4
  have hsub :
      T ⊆
        (oddAdjacentFirsts n).filter
          (fun u => Nat.Prime u ∧ ¬ Nat.Prime (u + 2) ∧
            ¬ Nat.Prime (2 * n - 2 - u) ∧ ¬ Nat.Prime (2 * n - u)) := by
    intro p hpT
    obtain ⟨hpr, hp13, hp_mod⟩ := hT p hpT
    have hp_le_sup : p ≤ T.sup id := Finset.le_sup (f := id) hpT
    have hp_lt_m : p < m := by omega
    refine Finset.mem_filter.mpr ⟨?_, hpr, ?_, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact ⟨(p - 1) / 2, by omega⟩
    · intro hpu2
      have hdvd : 3 ∣ (p + 2) := ⟨(p + 2) / 3, by omega⟩
      rcases hpu2.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
    · intro hpmu2
      have hdvd : 7 ∣ (2 * n - 2 - p) := ⟨(2 * n - 2 - p) / 7, by omega⟩
      rcases hpmu2.eq_one_or_self_of_dvd 7 hdvd with h1 | hself <;> omega
    · intro hpmu
      have hdvd : 5 ∣ (2 * n - p) := ⟨(2 * n - p) / 5, by omega⟩
      rcases hpmu.eq_one_or_self_of_dvd 5 hdvd with h1 | hself <;> omega
  have hle := Finset.card_le_card hsub
  omega

/-! ## Section 3: Full Inductive-Step Countermodel (`QRInductiveStepHypotheses` vs. `G(2n + 2) = 0`) -/

/-- Along `n = 105 * m + 3` (`m ≥ 1`), both boundary odd integers `2n - 3 = 3(70m + 1)` and
`2n - 1 = 5(42m + 1)` are composite, so `oddPrimeMarginal` is constant across the consecutive shift
triple `(2(n - 1), 2n, 2(n + 1))`. -/
theorem oddPrimeMarginal_const_along_wheel_triple {m : ℕ} (hm : 1 ≤ m) :
    oddPrimeMarginal (2 * (105 * m + 3 - 1)) = oddPrimeMarginal (2 * (105 * m + 3)) ∧
    oddPrimeMarginal (2 * (105 * m + 3 + 1)) = oddPrimeMarginal (2 * (105 * m + 3)) := by
  set n := 105 * m + 3
  have hcomp_lo : ¬ Nat.Prime (2 * n - 3) := by
    intro hp
    have hdvd : 3 ∣ (2 * n - 3) := ⟨70 * m + 1, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
  have hcomp_hi : ¬ Nat.Prime (2 * n - 1) := by
    intro hp
    have hdvd : 5 ∣ (2 * n - 1) := ⟨42 * m + 1, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 5 hdvd with h1 | hself <;> omega
  have hset_lo :
      (oddAntidiagonalFirsts (2 * (n - 1))).filter Nat.Prime =
        (oddAntidiagonalFirsts (2 * n)).filter Nat.Prime := by
    ext u
    simp only [oddAntidiagonalFirsts, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h3, hhi⟩, hodd⟩, hpr⟩
      exact ⟨⟨⟨h3, by omega⟩, hodd⟩, hpr⟩
    · rintro ⟨⟨⟨h3, hhi⟩, hodd⟩, hpr⟩
      have hne1 : u ≠ 2 * n - 3 := fun heq => hcomp_lo (heq ▸ hpr)
      have hne2 : u ≠ 2 * n - 4 := by
        rcases hodd with ⟨k, rfl⟩
        omega
      exact ⟨⟨⟨h3, by omega⟩, hodd⟩, hpr⟩
  have hset_hi :
      (oddAntidiagonalFirsts (2 * (n + 1))).filter Nat.Prime =
        (oddAntidiagonalFirsts (2 * n)).filter Nat.Prime := by
    ext u
    simp only [oddAntidiagonalFirsts, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h3, hhi⟩, hodd⟩, hpr⟩
      have hne1 : u ≠ 2 * n - 1 := fun heq => hcomp_hi (heq ▸ hpr)
      have hne2 : u ≠ 2 * n - 2 := by
        rcases hodd with ⟨k, rfl⟩
        omega
      exact ⟨⟨⟨h3, by omega⟩, hodd⟩, hpr⟩
    · rintro ⟨⟨⟨h3, hhi⟩, hodd⟩, hpr⟩
      exact ⟨⟨⟨h3, by omega⟩, hodd⟩, hpr⟩
  exact ⟨congrArg Finset.card hset_lo, congrArg Finset.card hset_hi⟩

/-- Modulo-`105` surviving index residues `{r < 105 : r % 3 ≠ 0 ∧ r % 5 ≠ 1 ∧ r % 7 ≠ 2}` for
`2 * j + 3` coprime to `105`. -/
private def wheelBlockSurvivingResidues : Finset ℕ :=
  (Finset.range 105).filter (fun r => r % 3 ≠ 0 ∧ r % 5 ≠ 1 ∧ r % 7 ≠ 2)

private theorem wheelBlockSurvivingResidues_card :
    wheelBlockSurvivingResidues.card = 48 := by decide

/-- Modulo-`105` wheel bound `oddPrimeMarginal (2 * (105 * m + 3)) ≤ 3 + 48 * m` for all `m ≥ 1`. -/
theorem oddPrimeMarginal_le_wheel {m : ℕ} (hm : 1 ≤ m) :
    oddPrimeMarginal (2 * (105 * m + 3)) ≤ 3 + 48 * m := by
  set n := 105 * m + 3
  have hcard_eq :
      oddPrimeMarginal (2 * n) =
        ((Finset.range (105 * m + 1)).filter (fun j => Nat.Prime (2 * j + 3))).card := by
    unfold oddPrimeMarginal
    rw [oddAntidiagonalFirsts_eq_image_range (by omega : 2 ≤ n)]
    have hn_sub : n - 2 = 105 * m + 1 := by omega
    rw [hn_sub, Finset.filter_image]
    exact Finset.card_image_of_injective _ (fun a b hab => by omega)
  let W := (Finset.range (105 * m)).filter (fun j => j % 3 ≠ 0 ∧ j % 5 ≠ 1 ∧ j % 7 ≠ 2)
  have hsub :
      (Finset.range (105 * m + 1)).filter (fun j => Nat.Prime (2 * j + 3)) ⊆
        Finset.range 3 ∪ W := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_rg, hpr⟩
    have hj_lt : j < 105 * m + 1 := Finset.mem_range.mp hj_rg
    by_cases hj3 : j < 3
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hj3)
    · apply Finset.mem_union_right
      have hmod3 : j % 3 ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ (2 * j + 3) := ⟨2 * (j / 3) + 1, by omega⟩
        rcases hpr.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
      have hmod5 : j % 5 ≠ 1 := by
        intro h1
        have hdvd : 5 ∣ (2 * j + 3) := ⟨2 * (j / 5) + 1, by omega⟩
        rcases hpr.eq_one_or_self_of_dvd 5 hdvd with h1' | hself <;> omega
      have hmod7 : j % 7 ≠ 2 := by
        intro h2
        have hdvd : 7 ∣ (2 * j + 3) := ⟨2 * (j / 7) + 1, by omega⟩
        rcases hpr.eq_one_or_self_of_dvd 7 hdvd with h1' | hself <;> omega
      have hj_ne_top : j ≠ 105 * m := fun htop => hmod3 (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmod3, hmod5, hmod7⟩
  have hW_eq :
      W = (Finset.range m ×ˢ wheelBlockSurvivingResidues).image
            (fun qr => 105 * qr.1 + qr.2) := by
    ext j
    simp only [W, wheelBlockSurvivingResidues, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hj_lt, hm3, hm5, hm7⟩
      refine ⟨(j / 105, j % 105), ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩⟩, by omega⟩
    · rintro ⟨⟨q, r⟩, ⟨hq, ⟨hr, hm3, hm5, hm7⟩⟩, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hW_card : W.card = 48 * m := by
    rw [hW_eq, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_range, wheelBlockSurvivingResidues_card]
      ring
    · intro a ha b hb hab
      dsimp only at hab
      have ha_r : a.2 < 105 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).1
      have hb_r : b.2 < 105 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).1
      exact Prod.ext (by omega) (by omega)
  rw [hcard_eq]
  calc
    ((Finset.range (105 * m + 1)).filter (fun j => Nat.Prime (2 * j + 3))).card
        ≤ (Finset.range 3 ∪ W).card := Finset.card_le_card hsub
    _ ≤ (Finset.range 3).card + W.card := Finset.card_union_le _ _
    _ = 3 + 48 * m := by rw [Finset.card_range, hW_card]

/-- Membership characterization of `initialOddSubset count`. -/
theorem mem_initialOddSubset_iff {count u : ℕ} :
    u ∈ initialOddSubset count ↔ Odd u ∧ 3 ≤ u ∧ u < 2 * count + 3 := by
  simp only [initialOddSubset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j + 1, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨k, rfl⟩, hlo, hhi⟩
    exact ⟨k - 1, by omega, by omega⟩

private theorem initialOddSubset_card (count : ℕ) :
    (initialOddSubset count).card = count := by
  unfold initialOddSubset
  rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]

private theorem qrCountermodelA1_card (f g : ℕ) :
    (qrCountermodelA1 f g).card = g := by
  unfold qrCountermodelA1
  rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]

private theorem qrCountermodelA2_card (f g : ℕ) :
    (qrCountermodelA2 f g).card = g := by
  unfold qrCountermodelA2
  rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]

private theorem qrCountermodelB1_card {n f g : ℕ} (h : 2 * f + 12 * g + 1 ≤ n - 4) :
    (qrCountermodelB1 n f g).card = g := by
  unfold qrCountermodelB1
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha_lt : a < g := Finset.mem_range.mp ha
  have hb_lt : b < g := Finset.mem_range.mp hb
  dsimp only at hab
  omega

private theorem qrCountermodelB2_card {n f g : ℕ} (h : 2 * f + 12 * g + 1 ≤ n - 4) :
    (qrCountermodelB2 n f g).card = g := by
  unfold qrCountermodelB2
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha_lt : a < g := Finset.mem_range.mp ha
  have hb_lt : b < g := Finset.mem_range.mp hb
  dsimp only at hab
  omega

/-- Parameterized five-block countermodel `F_0 ∪ A_1 ∪ A_2 ∪ B_1 ∪ B_2` over plain `(n, f, g)`. -/
private def qrCountermodelRaw (n f g : ℕ) : Finset ℕ :=
  initialOddSubset f ∪
    qrCountermodelA1 f g ∪
    qrCountermodelA2 f g ∪
    qrCountermodelB1 n f g ∪
    qrCountermodelB2 n f g

/-- Five-block decomposition of membership in `qrCountermodelRaw n f g`. -/
private theorem mem_qrCountermodelRaw_blocks {n f g u : ℕ} :
    u ∈ qrCountermodelRaw n f g ↔
      (Odd u ∧ 3 ≤ u ∧ u < 2 * f + 3) ∨
      (∃ i < g, u = 2 * f + 7 + 12 * i) ∨
      (∃ i < g, u = 2 * f + 13 + 12 * i) ∨
      (∃ i < g, u = (2 * n - 2) - (2 * f + 7 + 12 * i)) ∨
      (∃ i < g, u = (2 * n) - (2 * f + 13 + 12 * i)) := by
  simp only [qrCountermodelRaw, Finset.mem_union, mem_initialOddSubset_iff,
    qrCountermodelA1, qrCountermodelA2, qrCountermodelB1, qrCountermodelB2,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ((((h0 | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  · rintro (h0 | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
    · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    · exact Or.inr ⟨i, hi, rfl⟩

/-- Range and parity invariant for every element of `qrCountermodelRaw n f g`. -/
private theorem qrCountermodelRaw_odd_and_bounds {n f g u : ℕ}
    (hf_pos : 1 ≤ f) (hg : 1 ≤ g) (h_up : 2 * f + 12 * g + 5 ≤ n)
    (hu : u ∈ qrCountermodelRaw n f g) :
    Odd u ∧ 3 ≤ u ∧ u ≤ 2 * n - 2 * f - 9 := by
  rcases mem_qrCountermodelRaw_blocks.mp hu with
    ⟨hodd, hlo, hhi⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨hodd, hlo, by omega⟩
  · exact ⟨⟨f + 3 + 6 * i, by omega⟩, by omega, by omega⟩
  · exact ⟨⟨f + 6 + 6 * i, by omega⟩, by omega, by omega⟩
  · exact ⟨⟨n - f - 5 - 6 * i, by omega⟩, by omega, by omega⟩
  · exact ⟨⟨n - f - 7 - 6 * i, by omega⟩, by omega, by omega⟩

/-- Core combinatorial evaluation of `(G, R_1, R_3, R_4, B)` on `qrCountermodelRaw n f g` over plain
natural-number parameters `(n, f, g)`. -/
private theorem qrCountermodelRaw_core {n f g : ℕ}
    (hf_pos : 1 ≤ f) (hg : 1 ≤ g) (h_up : 2 * f + 12 * g + 5 ≤ n) :
    let S := qrCountermodelRaw n f g
    S.card = f + 4 * g ∧
    (∀ {x : ℕ}, n - 1 ≤ x → (oddAntidiagonalFirsts (2 * x)).filter (· ∈ S) = S) ∧
    qrPairCountG (2 * (n - 1)) (· ∈ S) = 2 * g ∧
    qrPairCountG (2 * n) (· ∈ S) = 2 * g ∧
    qrPairCountG (2 * (n + 1)) (· ∈ S) = 0 ∧
    qrShiftR1 n (· ∈ S) = 0 ∧
    qrShiftR3 n (· ∈ S) = 0 ∧
    qrShiftR4 n (· ∈ S) = 1 ∧
    qrBoundaryH n (· ∈ S) = 1 := by
  intro S
  have h_up' : 2 * f + 12 * g + 1 ≤ n - 4 := by omega
  have hdisj1 : Disjoint (initialOddSubset f) (qrCountermodelA1 f g) := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    have h0 := mem_initialOddSubset_iff.mp hu0
    rcases Finset.mem_image.mp hu1 with ⟨i, _, rfl⟩
    omega
  have hdisj2 : Disjoint (initialOddSubset f ∪ qrCountermodelA1 f g) (qrCountermodelA2 f g) := by
    rw [Finset.disjoint_left]
    intro u hu01 hu2
    rcases Finset.mem_image.mp hu2 with ⟨j, hj, rfl⟩
    have hj_lt : j < g := Finset.mem_range.mp hj
    rcases Finset.mem_union.mp hu01 with hu0 | hu1
    · have h0 := mem_initialOddSubset_iff.mp hu0; omega
    · rcases Finset.mem_image.mp hu1 with ⟨i, hi, heq⟩
      have hi_lt : i < g := Finset.mem_range.mp hi
      omega
  have hdisj3 :
      Disjoint (initialOddSubset f ∪ qrCountermodelA1 f g ∪ qrCountermodelA2 f g)
        (qrCountermodelB1 n f g) := by
    rw [Finset.disjoint_left]
    intro u hu012 huB1
    rcases Finset.mem_image.mp huB1 with ⟨j, hj, rfl⟩
    have hj_lt : j < g := Finset.mem_range.mp hj
    rcases Finset.mem_union.mp hu012 with (hu01 | hu2)
    · rcases Finset.mem_union.mp hu01 with hu0 | hu1
      · have h0 := mem_initialOddSubset_iff.mp hu0; omega
      · rcases Finset.mem_image.mp hu1 with ⟨i, hi, heq⟩
        have hi_lt : i < g := Finset.mem_range.mp hi; omega
    · rcases Finset.mem_image.mp hu2 with ⟨i, hi, heq⟩
      have hi_lt : i < g := Finset.mem_range.mp hi; omega
  have hdisj4 :
      Disjoint
        (initialOddSubset f ∪ qrCountermodelA1 f g ∪ qrCountermodelA2 f g ∪ qrCountermodelB1 n f g)
        (qrCountermodelB2 n f g) := by
    rw [Finset.disjoint_left]
    intro u hu_left huB2
    rcases Finset.mem_image.mp huB2 with ⟨j, hj, rfl⟩
    have hj_lt : j < g := Finset.mem_range.mp hj
    rcases Finset.mem_union.mp hu_left with (hu012 | huB1)
    · rcases Finset.mem_union.mp hu012 with (hu01 | hu2)
      · rcases Finset.mem_union.mp hu01 with hu0 | hu1
        · have h0 := mem_initialOddSubset_iff.mp hu0; omega
        · rcases Finset.mem_image.mp hu1 with ⟨i, hi, heq⟩
          have hi_lt : i < g := Finset.mem_range.mp hi; omega
      · rcases Finset.mem_image.mp hu2 with ⟨i, hi, heq⟩
        have hi_lt : i < g := Finset.mem_range.mp hi; omega
    · rcases Finset.mem_image.mp huB1 with ⟨i, hi, heq⟩
      have hi_lt : i < g := Finset.mem_range.mp hi; omega
  have hS_card : S.card = f + 4 * g := by
    dsimp only [S, qrCountermodelRaw]
    rw [Finset.card_union_of_disjoint hdisj4,
      Finset.card_union_of_disjoint hdisj3,
      Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1,
      initialOddSubset_card, qrCountermodelA1_card, qrCountermodelA2_card,
      qrCountermodelB1_card h_up', qrCountermodelB2_card h_up']
    omega
  have hfilt_S :
      ∀ {x : ℕ}, n - 1 ≤ x → (oddAntidiagonalFirsts (2 * x)).filter (· ∈ S) = S := by
    intro x hx_lo
    ext u
    simp only [Finset.mem_filter, oddAntidiagonalFirsts, Finset.mem_Icc]
    constructor
    · exact fun h => h.2
    · intro huS
      obtain ⟨hodd, h3, hhi⟩ := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up huS
      exact ⟨⟨⟨h3, by omega⟩, hodd⟩, huS⟩
  have hG_prev : qrPairCountG (2 * (n - 1)) (· ∈ S) = 2 * g := by
    unfold qrPairCountG
    have hset :
        (oddAntidiagonalFirsts (2 * (n - 1))).filter
          (fun u => u ∈ S ∧ (2 * (n - 1) - u) ∈ S) =
          qrCountermodelA1 f g ∪ qrCountermodelB1 n f g := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨_, huS, hvS⟩
        have hu_bd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up huS
        have hv_bd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up hvS
        rcases mem_qrCountermodelRaw_blocks.mp huS with
          ⟨_, _, hu0⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exfalso; omega
        · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
        · exfalso
          rcases mem_qrCountermodelRaw_blocks.mp hvS with
            ⟨_, _, hv0⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;> omega
        · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
        · exfalso
          rcases mem_qrCountermodelRaw_blocks.mp hvS with
            ⟨_, _, hv0⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;> omega
      · rintro (huA1 | huB1)
        · rcases Finset.mem_image.mp huA1 with ⟨i, hi, rfl⟩
          have hi_lt : i < g := Finset.mem_range.mp hi
          have huS : 2 * f + 7 + 12 * i ∈ S :=
            mem_qrCountermodelRaw_blocks.mpr (Or.inr (Or.inl ⟨i, hi_lt, rfl⟩))
          have hv_eq : 2 * (n - 1) - (2 * f + 7 + 12 * i) = (2 * n - 2) - (2 * f + 7 + 12 * i) := by
            omega
          have hvS : 2 * (n - 1) - (2 * f + 7 + 12 * i) ∈ S := by
            rw [hv_eq]
            exact mem_qrCountermodelRaw_blocks.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi_lt, rfl⟩))))
          have huA : 2 * f + 7 + 12 * i ∈ oddAntidiagonalFirsts (2 * (n - 1)) :=
            (Finset.mem_filter.mp ((hfilt_S (le_refl _)).symm ▸ huS)).1
          exact ⟨huA, huS, hvS⟩
        · rcases Finset.mem_image.mp huB1 with ⟨i, hi, rfl⟩
          have hi_lt : i < g := Finset.mem_range.mp hi
          have huS : (2 * n - 2) - (2 * f + 7 + 12 * i) ∈ S :=
            mem_qrCountermodelRaw_blocks.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi_lt, rfl⟩))))
          have hv_eq : 2 * (n - 1) - ((2 * n - 2) - (2 * f + 7 + 12 * i)) = 2 * f + 7 + 12 * i := by
            omega
          have hvS : 2 * (n - 1) - ((2 * n - 2) - (2 * f + 7 + 12 * i)) ∈ S := by
            rw [hv_eq]
            exact mem_qrCountermodelRaw_blocks.mpr (Or.inr (Or.inl ⟨i, hi_lt, rfl⟩))
          have huA : (2 * n - 2) - (2 * f + 7 + 12 * i) ∈ oddAntidiagonalFirsts (2 * (n - 1)) :=
            (Finset.mem_filter.mp ((hfilt_S (le_refl _)).symm ▸ huS)).1
          exact ⟨huA, huS, hvS⟩
    have hdisj_AB1 : Disjoint (qrCountermodelA1 f g) (qrCountermodelB1 n f g) := by
      rw [Finset.disjoint_left]
      intro u hu1 huB
      rcases Finset.mem_image.mp hu1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp huB with ⟨j, hj, heq⟩
      have hi_lt : i < g := Finset.mem_range.mp hi
      have hj_lt : j < g := Finset.mem_range.mp hj
      omega
    rw [hset, Finset.card_union_of_disjoint hdisj_AB1, qrCountermodelA1_card,
      qrCountermodelB1_card h_up']
    omega
  have hG_curr : qrPairCountG (2 * n) (· ∈ S) = 2 * g := by
    unfold qrPairCountG
    have hset :
        (oddAntidiagonalFirsts (2 * n)).filter
          (fun u => u ∈ S ∧ (2 * n - u) ∈ S) =
          qrCountermodelA2 f g ∪ qrCountermodelB2 n f g := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨_, huS, hvS⟩
        have hu_bd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up huS
        have hv_bd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up hvS
        rcases mem_qrCountermodelRaw_blocks.mp huS with
          ⟨_, _, hu0⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exfalso; omega
        · exfalso
          rcases mem_qrCountermodelRaw_blocks.mp hvS with
            ⟨_, _, hv0⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;> omega
        · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
        · exfalso
          rcases mem_qrCountermodelRaw_blocks.mp hvS with
            ⟨_, _, hv0⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;> omega
        · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
      · rintro (huA2 | huB2)
        · rcases Finset.mem_image.mp huA2 with ⟨i, hi, rfl⟩
          have hi_lt : i < g := Finset.mem_range.mp hi
          have huS : 2 * f + 13 + 12 * i ∈ S :=
            mem_qrCountermodelRaw_blocks.mpr (Or.inr (Or.inr (Or.inl ⟨i, hi_lt, rfl⟩)))
          have hvS : 2 * n - (2 * f + 13 + 12 * i) ∈ S :=
            mem_qrCountermodelRaw_blocks.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi_lt, rfl⟩))))
          have huA : 2 * f + 13 + 12 * i ∈ oddAntidiagonalFirsts (2 * n) :=
            (Finset.mem_filter.mp ((hfilt_S (by omega : n - 1 ≤ n)).symm ▸ huS)).1
          exact ⟨huA, huS, hvS⟩
        · rcases Finset.mem_image.mp huB2 with ⟨i, hi, rfl⟩
          have hi_lt : i < g := Finset.mem_range.mp hi
          have huS : 2 * n - (2 * f + 13 + 12 * i) ∈ S :=
            mem_qrCountermodelRaw_blocks.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi_lt, rfl⟩))))
          have hv_eq : 2 * n - (2 * n - (2 * f + 13 + 12 * i)) = 2 * f + 13 + 12 * i := by omega
          have hvS : 2 * n - (2 * n - (2 * f + 13 + 12 * i)) ∈ S := by
            rw [hv_eq]
            exact mem_qrCountermodelRaw_blocks.mpr (Or.inr (Or.inr (Or.inl ⟨i, hi_lt, rfl⟩)))
          have huA : 2 * n - (2 * f + 13 + 12 * i) ∈ oddAntidiagonalFirsts (2 * n) :=
            (Finset.mem_filter.mp ((hfilt_S (by omega : n - 1 ≤ n)).symm ▸ huS)).1
          exact ⟨huA, huS, hvS⟩
    have hdisj_AB2 : Disjoint (qrCountermodelA2 f g) (qrCountermodelB2 n f g) := by
      rw [Finset.disjoint_left]
      intro u hu2 huB
      rcases Finset.mem_image.mp hu2 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp huB with ⟨j, hj, heq⟩
      have hi_lt : i < g := Finset.mem_range.mp hi
      have hj_lt : j < g := Finset.mem_range.mp hj
      omega
    rw [hset, Finset.card_union_of_disjoint hdisj_AB2, qrCountermodelA2_card,
      qrCountermodelB2_card h_up']
    omega
  have hG_next : qrPairCountG (2 * (n + 1)) (· ∈ S) = 0 := by
    unfold qrPairCountG
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _
    rintro ⟨huS, hvS⟩
    have hu_bd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up huS
    have hv_bd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up hvS
    rcases mem_qrCountermodelRaw_blocks.mp huS with
      ⟨_, _, hu0⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · omega
    · rcases mem_qrCountermodelRaw_blocks.mp hvS with
        ⟨_, _, hv0⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;> omega
    · rcases mem_qrCountermodelRaw_blocks.mp hvS with
        ⟨_, _, hv0⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;> omega
    · rcases mem_qrCountermodelRaw_blocks.mp hvS with
        ⟨_, _, hv0⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;> omega
    · rcases mem_qrCountermodelRaw_blocks.mp hvS with
        ⟨_, _, hv0⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;> omega
  have hconsec_le : ∀ {u : ℕ}, u ∈ S → (u + 2) ∈ S → u ≤ 2 * f := by
    intro u huS hu2S
    rcases mem_qrCountermodelRaw_blocks.mp huS with
      ⟨_, _, hu0⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    rcases mem_qrCountermodelRaw_blocks.mp hu2S with
      ⟨_, _, hv0⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;>
    omega
  have hR1 : qrShiftR1 n (· ∈ S) = 0 := by
    unfold qrShiftR1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _
    rintro ⟨huS, hu2S, hmu2S, _⟩
    have hle := hconsec_le huS hu2S
    have hbd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up hmu2S
    omega
  have hR3 : qrShiftR3 n (· ∈ S) = 0 := by
    unfold qrShiftR3
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _
    rintro ⟨huS, hu2S, _, hmuS⟩
    have hle := hconsec_le huS hu2S
    have hbd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up hmuS
    omega
  have hR4 : qrShiftR4 n (· ∈ S) = 1 := by
    unfold qrShiftR4
    have hsing :
        (oddAdjacentFirsts n).filter
          (fun u => u ∈ S ∧ (u + 2) ∉ S ∧ (2 * n - 2 - u) ∉ S ∧ (2 * n - u) ∉ S) =
          {2 * f + 1} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton, oddAdjacentFirsts, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hu_lo, _⟩, hu_odd⟩, huS, hu2_not, hmu2_not, hmu_not⟩
        rcases mem_qrCountermodelRaw_blocks.mp huS with
          ⟨_, _, hu0⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · by_contra hne
          apply hu2_not
          rcases hu_odd with ⟨k, rfl⟩
          exact mem_qrCountermodelRaw_blocks.mpr
            (Or.inl ⟨⟨k + 1, by omega⟩, by omega, by omega⟩)
        · exfalso
          apply hmu2_not
          exact mem_qrCountermodelRaw_blocks.mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
        · exfalso
          apply hmu_not
          exact mem_qrCountermodelRaw_blocks.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))))
        · exfalso
          apply hmu2_not
          have heq : 2 * n - 2 - ((2 * n - 2) - (2 * f + 7 + 12 * i)) = 2 * f + 7 + 12 * i := by
            omega
          rw [heq]
          exact mem_qrCountermodelRaw_blocks.mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
        · exfalso
          apply hmu_not
          have heq : 2 * n - ((2 * n) - (2 * f + 13 + 12 * i)) = 2 * f + 13 + 12 * i := by
            omega
          rw [heq]
          exact mem_qrCountermodelRaw_blocks.mpr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
      · rintro rfl
        refine ⟨⟨⟨by omega, by omega⟩, ⟨f, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
        · exact mem_qrCountermodelRaw_blocks.mpr
            (Or.inl ⟨⟨f, rfl⟩, by omega, by omega⟩)
        · intro h2f3
          rcases mem_qrCountermodelRaw_blocks.mp h2f3 with
            ⟨_, _, h0⟩ | ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩ <;> omega
        · intro hm2
          have hbd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up hm2; omega
        · intro hm0
          have hbd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up hm0; omega
    rw [hsing, Finset.card_singleton]
  have h3_in : 3 ∈ S :=
    mem_qrCountermodelRaw_blocks.mpr (Or.inl ⟨⟨1, rfl⟩, le_rfl, by omega⟩)
  have h2n1_not : (2 * n - 1) ∉ S := by
    intro hmem
    have hbd := qrCountermodelRaw_odd_and_bounds hf_pos hg h_up hmem
    omega
  have hbd_S : qrBoundaryH n (· ∈ S) = 1 := by
    unfold qrBoundaryH
    simp [h3_in, h2n1_not]
  exact ⟨hS_card, fun hx => hfilt_S hx, hG_prev, hG_curr, hG_next, hR1, hR3, hR4, hbd_S⟩

/-- **Full Inductive-Step Countermodel to Qazaqzeh–Rawashdeh (`arXiv:2611.09007v1`, pp. 4–6)**:
For every `m ≥ 1` and `g ≥ 1` with `4 * g + 1 ≤ oddPrimeMarginal (2 * (105 * m + 3))` and
`4 * g + 8 ≤ 9 * m`, let `n = 105 * m + 3` and `S = qrCountermodelSet m g`. Then `P := (· ∈ S)`
satisfies **every** premise of the paper's Case 1 inductive step (`QRInductiveStepHypotheses n g P`,
including exact true odd-prime marginals, Lemma 2.4 Eqs. (2)–(3), Eq. (5) sub-half density,
`G_S(2n - 2) = 2 * g > 0`, `G_S(2n) = 2 * g > 0`, `R_1(n, S) = 0`, and `R_3(n, S) = 0`), yet
`G_S(2n + 2) = 0` because `R_2(n, S) = 2 * g` absorbs the entire Goldbach pair count into
`H_S(2n + 2)`. -/
theorem qr_inductive_step_countermodel {m g : ℕ}
    (hm : 1 ≤ m) (hg : 1 ≤ g)
    (hP_ge : 4 * g + 1 ≤ oddPrimeMarginal (2 * (105 * m + 3)))
    (hgap : 4 * g + 8 ≤ 9 * m) :
    let n := 105 * m + 3
    let S := qrCountermodelSet m g
    QRInductiveStepHypotheses n g (· ∈ S) ∧
    qrShiftR2 n (· ∈ S) = 2 * g ∧
    qrShiftR4 n (· ∈ S) = 1 ∧
    qrBoundaryH n (· ∈ S) = 1 ∧
    qrPairCountG (2 * (n + 1)) (· ∈ S) = 0 := by
  dsimp only
  have hP_wheel : oddPrimeMarginal (2 * (105 * m + 3)) ≤ 3 + 48 * m :=
    oddPrimeMarginal_le_wheel hm
  obtain ⟨hconst_lo, hconst_hi⟩ := oddPrimeMarginal_const_along_wheel_triple hm
  have hf_pos : 1 ≤ oddPrimeMarginal (2 * (105 * m + 3)) - 4 * g := by omega
  have h_up :
      2 * (oddPrimeMarginal (2 * (105 * m + 3)) - 4 * g) + 12 * g + 5 ≤ 105 * m + 3 := by
    omega
  have hraw :
      qrCountermodelSet m g =
        qrCountermodelRaw (105 * m + 3) (oddPrimeMarginal (2 * (105 * m + 3)) - 4 * g) g := rfl
  obtain ⟨hS_card, hfilt_S, hG_prev, hG_curr, hG_next, hR1, hR3, hR4, hbd_S⟩ :=
    qrCountermodelRaw_core hf_pos hg h_up
  rw [← hraw] at hS_card hfilt_S hG_prev hG_curr hG_next hR1 hR3 hR4 hbd_S
  have hmarg :
      ∀ x ∈ ({105 * m + 3 - 1, 105 * m + 3, 105 * m + 3 + 1} : Finset ℕ),
        ((oddAntidiagonalFirsts (2 * x)).filter (· ∈ qrCountermodelSet m g)).card =
          oddPrimeMarginal (2 * x) := by
    intro x hx
    have hx_cases : x = 105 * m + 3 - 1 ∨ x = 105 * m + 3 ∨ x = 105 * m + 3 + 1 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx
    rcases hx_cases with rfl | rfl | rfl
    · rw [hfilt_S (le_refl _), hS_card, hconst_lo]; omega
    · rw [hfilt_S (by omega), hS_card]; omega
    · rw [hfilt_S (by omega), hS_card, hconst_hi]; omega
  have hlem24_2 :
      ∀ x ∈ ({105 * m + 3 - 1, 105 * m + 3, 105 * m + 3 + 1} : Finset ℕ),
        qrPairCountG (2 * x) (· ∈ qrCountermodelSet m g) +
          qrPairCountH (2 * x) (· ∈ qrCountermodelSet m g) =
          oddPrimeMarginal (2 * x) := by
    intro x hx
    have hx_cases : x = 105 * m + 3 - 1 ∨ x = 105 * m + 3 ∨ x = 105 * m + 3 + 1 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx
    have hx2 : 2 ≤ x := by rcases hx_cases with rfl | rfl | rfl <;> omega
    rw [(qr_lemma_marginal_identities hx2 (· ∈ qrCountermodelSet m g)).1, hmarg x hx]
  have hlem24_3 :
      ∀ x ∈ ({105 * m + 3 - 1, 105 * m + 3, 105 * m + 3 + 1} : Finset ℕ),
        qrPairCountD (2 * x) (· ∈ qrCountermodelSet m g) +
          qrPairCountK (2 * x) (· ∈ qrCountermodelSet m g) =
          (x - 2) - oddPrimeMarginal (2 * x) := by
    intro x hx
    have hx_cases : x = 105 * m + 3 - 1 ∨ x = 105 * m + 3 ∨ x = 105 * m + 3 + 1 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx
    have hx2 : 2 ≤ x := by rcases hx_cases with rfl | rfl | rfl <;> omega
    rw [(qr_lemma_marginal_identities hx2 (· ∈ qrCountermodelSet m g)).2, hmarg x hx]
  have heq5 :
      ∀ x ∈ ({105 * m + 3 - 1, 105 * m + 3, 105 * m + 3 + 1} : Finset ℕ),
        2 * oddPrimeMarginal (2 * x) < x - 2 := by
    intro x hx
    have hx_cases : x = 105 * m + 3 - 1 ∨ x = 105 * m + 3 ∨ x = 105 * m + 3 + 1 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx
    rcases hx_cases with rfl | rfl | rfl
    · rw [hconst_lo]; omega
    · omega
    · rw [hconst_hi]; omega
  have hH_prev_eq :
      qrPairCountH (2 * (105 * m + 3 - 1)) (· ∈ qrCountermodelSet m g) =
        oddPrimeMarginal (2 * (105 * m + 3)) - 2 * g := by
    have h1 := hlem24_2 (105 * m + 3 - 1) (by simp)
    rw [hG_prev, hconst_lo] at h1
    omega
  have hH_next_eq :
      qrPairCountH (2 * (105 * m + 3 + 1)) (· ∈ qrCountermodelSet m g) =
        oddPrimeMarginal (2 * (105 * m + 3)) := by
    have h1 := hlem24_2 (105 * m + 3 + 1) (by simp)
    rw [hG_next, hconst_hi] at h1
    omega
  have hexact :=
    qr_exact_shift_identity_with_boundary (by omega : 3 ≤ 105 * m + 3) (· ∈ qrCountermodelSet m g)
  rw [hH_prev_eq, hH_next_eq, hR1, hR3, hR4, hbd_S] at hexact
  have hR2 : qrShiftR2 (105 * m + 3) (· ∈ qrCountermodelSet m g) = 2 * g := by omega
  refine ⟨{
    three_le_n := by omega
    goldbach_mult_pos := hg
    exact_odd_prime_marginals := hmarg
    lemma24_eq2 := hlem24_2
    lemma24_eq3 := hlem24_3
    eq5_subhalf_density := heq5
    ind_hyp_prev := hG_prev
    ind_hyp_curr := hG_curr
    case1_R1_zero := hR1
    case1_R3_zero := hR3
  }, hR2, hR4, hbd_S, hG_next⟩

/-- Helper producing `k` distinct odd primes `≥ 3` via `Nat.exists_infinite_primes`. -/
private theorem exists_finset_odd_primes (k : ℕ) :
    ∃ T : Finset ℕ, T.card = k ∧ ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    rcases ih with ⟨T, hcard, hT⟩
    let N := max 3 (T.sup id + 1)
    obtain ⟨p, hp_ge, hpr⟩ := Nat.exists_infinite_primes N
    have hp_not_mem : p ∉ T := by
      intro hmem
      have hle : p ≤ T.sup id := Finset.le_sup (f := id) hmem
      omega
    refine ⟨insert p T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not_mem, hcard]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact ⟨hpr, by omega⟩
      · exact hT x hxT

/-- **Inductive-Step Failure at Arbitrarily Large Prescribed Goldbach Multiplicity `2 * g`**:
For every `g ≥ 1` and every threshold `M0 : ℕ`, there exists `m ≥ M0` (`1 ≤ m`) such that
`S = qrCountermodelSet m g` satisfies `QRInductiveStepHypotheses (105 * m + 3) g (· ∈ S)` (with
`G_S(2n - 2) = 2 * g > 0` and `G_S(2n) = 2 * g > 0`), while `G_S(2n + 2) = 0` and
`R_2(n, S) = 2 * g`. -/
theorem qr_inductive_step_fails_for_arbitrary_goldbach_multiplicity
    {g : ℕ} (hg : 1 ≤ g) (M0 : ℕ) :
    ∃ m : ℕ, M0 ≤ m ∧ 1 ≤ m ∧
      let n := 105 * m + 3
      let S := qrCountermodelSet m g
      QRInductiveStepHypotheses n g (· ∈ S) ∧
      qrShiftR2 n (· ∈ S) = 2 * g ∧
      qrPairCountG (2 * (n + 1)) (· ∈ S) = 0 := by
  obtain ⟨T, hT_card, hT⟩ := exists_finset_odd_primes (4 * g + 1)
  let m := max (M0 + 1) (max (g + 1) (T.sup id))
  have hm_ge : M0 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hgap : 4 * g + 8 ≤ 9 * m := by omega
  have hP_ge : 4 * g + 1 ≤ oddPrimeMarginal (2 * (105 * m + 3)) := by
    unfold oddPrimeMarginal
    have hsub : T ⊆ (oddAntidiagonalFirsts (2 * (105 * m + 3))).filter Nat.Prime := by
      intro p hpT
      obtain ⟨hpr, hp3⟩ := hT p hpT
      have hp_le_sup : p ≤ T.sup id := Finset.le_sup (f := id) hpT
      have hp_le_m : p ≤ m := le_trans hp_le_sup (le_trans (le_max_right _ _) (le_max_right _ _))
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, by omega⟩,
          hpr.odd_of_ne_two (by omega)⟩, hpr⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨hhyp, hR2, _, _, hG0⟩ := qr_inductive_step_countermodel hm1 hg hP_ge hgap
  exact ⟨m, hm_ge, hm1, hhyp, hR2, hG0⟩

end TruthMines.GoldbachSpectralReflection
