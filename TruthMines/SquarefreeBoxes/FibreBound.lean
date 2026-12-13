import TruthMines.SquarefreeBoxes.Classes

/-!
# Uniform tail estimate on almost all fibres

A single nonzero polynomial cuts out the discarded base parameters.
Its degree, the initial scale and the implied constant are independent
of both the horizon and the threshold.
-/

open Real Finset MvPolynomial
noncomputable section
namespace SquarefreeBoxes

variable {τ : Type}

/-- A constant nonzero coefficient controls reduction, and a Bezout
identity with the slope controls ramification. -/
def Prepared (p : Poly τ) : Prop :=
  (∃ i : ℕ, ∃ a : ℤ, a ≠ 0 ∧ p.coeff i = C a) ∧
  ∃ G : MvPolynomial τ ℤ, G ≠ 0 ∧ ∀ t, Resultant (fibre p t) (output G t)

lemma rational_output (G : MvPolynomial τ ℤ) (t : τ → ℕ) :
    aeval (point t) (map (Int.castRingHom ℚ) G) = (output G t : ℚ) := by
  let φ := Int.castRingHom ℚ
  let u := fun i => (t i : ℤ)
  have he : point t = φ ∘ u := by ext; simp [point, φ, u]
  rw [aeval_eq_eval, he, eval_map]
  change eval₂ φ (φ ∘ u) G = φ (eval u G)
  simpa only [eval₂_id, RingHom.comp_id] using (eval₂_comp_left φ (RingHom.id _) u G).symm

lemma fibre_coeff {p : Poly τ} {a : ℤ} {i : ℕ} (h : p.coeff i = C a) (t : τ → ℕ) :
    (fibre p t).coeff i = a := by
  rw [fibre, atBase, Polynomial.coeff_map, h]
  simp

def FibreBound (p : Poly τ) (ε : ℝ) : Prop :=
  ∃ (q : MvPolynomial τ ℚ) (K H₀ : ℝ), q ≠ 0 ∧ 0 < K ∧
  ∀ H : ℝ, 1 ≤ H → H₀ ≤ H → ∀ t : τ → ℕ, (∀ i, (t i : ℝ) ≤ H) → aeval (point t) q ≠ 0 →
  ∀ Z : ℝ, 0 < Z → Z ≤ H → ∀ s : Finset ℕ,
    (∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ H ∧ Large (fibre p t) Z n) →
    Z * #s ≤ K * H ^ (1+ε)

theorem Prepared.fibre_bound [Fintype τ] {p : Poly τ} (h : Prepared p) {ε : ℝ} (hε : 0 < ε) :
    FibreBound p ε := by
  classical
  obtain ⟨⟨i,a,ha,hi⟩,G,hG,hg⟩ := h
  have he := half_pos hε
  obtain ⟨q,K,H₀,hq,hK,h⟩ := class_bound p he
  let B : ℝ := ((max p.natDegree a.natAbs : ℕ) : ℝ)
  obtain ⟨A,hA,hc⟩ := output_choices G (B := B) (by unfold B; positivity) he
  let Q : MvPolynomial τ ℚ := q * map (Int.castRingHom ℚ) G * ∏ j, X j
  have hn : Q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hq ?_) (prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)
    exact (map_injective (Int.castRingHom ℚ) Int.cast_injective).ne hG |>.trans_eq (map_zero _)
  refine ⟨Q,A*K,H₀,hn,mul_pos hA hK,?_⟩
  intro H hH h₀ t ht hqt Z hZ hZH s hs
  unfold Q at hqt
  rw [map_mul,map_mul,rational_output,map_prod] at hqt
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hqt
  obtain ⟨h₁,hg'⟩ := mul_ne_zero_iff.mp h₁
  have hne := Int.cast_ne_zero.mp hg'
  have ht' : Inside H t := by
    refine fun j => ⟨?_,ht j⟩
    have hh := prod_ne_zero_iff.mp h₂ j (mem_univ _)
    rw [aeval_X] at hh
    exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hh)
  have hB : ((max (fibre p t).natDegree ((fibre p t).coeff i).natAbs : ℕ) : ℝ) ≤ B := by
    rw [fibre_coeff hi]
    exact Nat.cast_le.mpr (max_le_max Polynomial.natDegree_map_le le_rfl)
  have hfit : (fibre p t).coeff i ≠ 0 := by rwa [fibre_coeff hi]
  refine ((h H hH h₀ t ht' h₁).total hK hZ hZH hne (hg t) hfit hB s
    (fun n hns => ⟨(hs n hns).1,(hs n hns).2.1⟩) (fun n hns => (hs n hns).2.2)).trans ?_
  have hHp := zero_lt_one.trans_le hH
  have he' := hc H hH t ht hne (sfDivisors (output G t).natAbs)
    (fun _ hb => (mem_sfDivisors (Int.natAbs_pos.mpr hne)).mp hb)
  refine (mul_le_mul_of_nonneg_right he' (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← rpow_add hHp, show ε/2 + (1 + ε/2) = 1+ε by ring]

end SquarefreeBoxes
