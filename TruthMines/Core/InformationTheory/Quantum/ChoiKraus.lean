module

public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace

/-!
# Completely Positive Maps, Choi's Theorem, Kraus Representations, and Quantum Channels

Shared formalization of finite-dimensional quantum channels and Choi's complete-positivity theorem
under the `quantum-many-body-info` Core track:
- Blockwise ancilla lifting `liftLeft α Φ` ($\mathrm{id}_{M_\alpha} \otimes \Phi$) and positivity /
  complete-positivity / trace-preservation / unitality predicates;
- The Choi–Jamiołkowski matrix `choiMatrix Φ` via the unnormalized maximally entangled state
  `maxEntProj ι`, with linear Choi inversion `apply_eq_sum_choiMatrix` and trace-preservation
  criterion `isTracePreserving_iff_partialTraceRight_choiMatrix`;
- **Choi–Kraus Theorem (Choi 1975)**: complete three-way equivalence between
  `IsCompletelyPositive Φ`, `(choiMatrix Φ).PosSemidef`, and existence of a finite Kraus
  operator-sum representation `Φ X = ∑ r, K r * X * (K r)ᴴ` (with rank at most `|ι| * |κ|`),
  together with `isTracePreserving_iff_sum_conjTranspose_mul_eq_one`;
- `QuantumChannel ι κ` (CPTP linear maps), action on `DensityMatrix`, Hermiticity preservation, and
  canonical channels (`id`, `comp`, `conjUnitary`, `partialTraceRight`, `partialTraceLeft`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder

namespace TruthMines.Core.InformationTheory.Quantum

/-! ## Ancilla lifting and superoperator predicates -/

section Superoperators

variable {ι κ μ : Type*}

/-- The `(a₁, a₂)`-block of a bipartite matrix `M : Matrix (α × ι) (α × ι) ℂ`. -/
def blockSlice {α : Type*} (M : Matrix (α × ι) (α × ι) ℂ) (a₁ a₂ : α) : Matrix ι ι ℂ :=
  Matrix.of fun i₁ i₂ => M (a₁, i₁) (a₂, i₂)

@[simp]
theorem blockSlice_apply {α : Type*} (M : Matrix (α × ι) (α × ι) ℂ)
    (a₁ a₂ : α) (i₁ i₂ : ι) :
    blockSlice M a₁ a₂ i₁ i₂ = M (a₁, i₁) (a₂, i₂) := rfl

@[simp]
theorem blockSlice_add {α : Type*} (M N : Matrix (α × ι) (α × ι) ℂ) (a₁ a₂ : α) :
    blockSlice (M + N) a₁ a₂ = blockSlice M a₁ a₂ + blockSlice N a₁ a₂ := rfl

@[simp]
theorem blockSlice_smul {α : Type*} (c : ℂ) (M : Matrix (α × ι) (α × ι) ℂ) (a₁ a₂ : α) :
    blockSlice (c • M) a₁ a₂ = c • blockSlice M a₁ a₂ := rfl

/-- Blockwise ancilla lifting `id_{M_α} ⊗ Φ` acting on `Matrix (α × ι) (α × ι) ℂ`. -/
def liftLeft (α : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix (α × ι) (α × ι) ℂ →ₗ[ℂ] Matrix (α × κ) (α × κ) ℂ where
  toFun M := Matrix.of fun p q => Φ (blockSlice M p.1 q.1) p.2 q.2
  map_add' M N := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    simp [map_add]
  map_smul' c M := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    simp [map_smul]

@[simp]
theorem liftLeft_apply (α : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (M : Matrix (α × ι) (α × ι) ℂ) (a₁ a₂ : α) (k₁ k₂ : κ) :
    liftLeft α Φ M (a₁, k₁) (a₂, k₂) = Φ (blockSlice M a₁ a₂) k₁ k₂ := rfl

@[simp]
theorem liftLeft_kronecker (α : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (A : Matrix α α ℂ) (X : Matrix ι ι ℂ) :
    liftLeft α Φ (A ⊗ₖ X) = A ⊗ₖ Φ X := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  have hblk : blockSlice (A ⊗ₖ X) a₁ a₂ = A a₁ a₂ • X := by
    ext i₁ i₂
    simp
  simp [hblk, map_smul]

theorem liftLeft_submatrix_prodCongrLeft {α β : Type*} (e : α ≃ β)
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (M : Matrix (β × ι) (β × ι) ℂ) :
    liftLeft α Φ
        (M.submatrix (Equiv.prodCongrLeft fun _ => e) (Equiv.prodCongrLeft fun _ => e)) =
      (liftLeft β Φ M).submatrix
        (Equiv.prodCongrLeft fun _ => e) (Equiv.prodCongrLeft fun _ => e) := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  have hblk :
      blockSlice
          (M.submatrix (Equiv.prodCongrLeft fun _ => e) (Equiv.prodCongrLeft fun _ => e)) a₁ a₂ =
        blockSlice M (e a₁) (e a₂) := by
    ext i₁ i₂
    rfl
  simp [hblk]

/-- A linear map between complex matrix algebras is positive if it preserves `Matrix.PosSemidef`. -/
def IsPositiveMap [Fintype ι] [Fintype κ] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ ⦃X : Matrix ι ι ℂ⦄, X.PosSemidef → (Φ X).PosSemidef

/-- A linear map `Φ` is completely positive if `id_{M_n} ⊗ Φ` preserves `Matrix.PosSemidef` for
every finite ancilla dimension `n : ℕ`. -/
def IsCompletelyPositive [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ (n : ℕ) ⦃M : Matrix (Fin n × ι) (Fin n × ι) ℂ⦄,
    M.PosSemidef → (liftLeft (Fin n) Φ M).PosSemidef

/-- A linear map `Φ` is trace-preserving if `Tr(Φ(X)) = Tr(X)` for all `X`. -/
def IsTracePreserving [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ X : Matrix ι ι ℂ, (Φ X).trace = X.trace

/-- Complete positivity lifts to any finite ancilla index type `α` in any universe. -/
theorem IsCompletelyPositive.liftLeft_posSemidef {α : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCompletelyPositive Φ)
    {M : Matrix (α × ι) (α × ι) ℂ} (hM : M.PosSemidef) :
    (liftLeft α Φ M).PosSemidef := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let ep : Fin (Fintype.card α) × ι ≃ α × ι := Equiv.prodCongrLeft fun _ => e
  let eq : Fin (Fintype.card α) × κ ≃ α × κ := Equiv.prodCongrLeft fun _ => e
  have hMe : (M.submatrix ep ep).PosSemidef := hM.submatrix ep
  have hL : (liftLeft (Fin (Fintype.card α)) Φ (M.submatrix ep ep)).PosSemidef :=
    hΦ (Fintype.card α) hMe
  have hEq :
      liftLeft (Fin (Fintype.card α)) Φ (M.submatrix ep ep) =
        (liftLeft α Φ M).submatrix eq eq :=
    liftLeft_submatrix_prodCongrLeft e Φ M
  rw [hEq, Matrix.posSemidef_submatrix_equiv eq] at hL
  exact hL

/-- Every completely positive map is positive. -/
theorem IsCompletelyPositive.isPositiveMap [Fintype ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCompletelyPositive Φ) :
    IsPositiveMap Φ := by
  intro X hX
  let e₁ : ι ≃ Unit × ι := (Equiv.punitProd ι).symm
  let e₂ : κ ≃ Unit × κ := (Equiv.punitProd κ).symm
  have hXU : (X.submatrix e₁.symm e₁.symm).PosSemidef := hX.submatrix e₁.symm
  have hL : (liftLeft Unit Φ (X.submatrix e₁.symm e₁.symm)).PosSemidef :=
    hΦ.liftLeft_posSemidef hXU
  have hEq : (liftLeft Unit Φ (X.submatrix e₁.symm e₁.symm)).submatrix e₂ e₂ = Φ X := by
    ext k₁ k₂
    have hblk : blockSlice (X.submatrix e₁.symm e₁.symm) () () = X := by
      ext i₁ i₂
      rfl
    simp [e₂, hblk]
  rw [← hEq]
  exact hL.submatrix e₂

end Superoperators

/-! ## Choi–Jamiołkowski matrix and Choi–Kraus theorem -/

section ChoiKrausTheorem

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unnormalized maximally entangled vector `|Ω⟩ = ∑_i |i, i⟩` on `ι × ι`. -/
def maxEntVec (ι : Type*) [DecidableEq ι] : ι × ι → ℂ :=
  fun p => if p.1 = p.2 then 1 else 0

/-- Unnormalized maximally entangled rank-1 positive-semidefinite operator `|Ω⟩⟨Ω|` on `ι × ι`. -/
def maxEntProj (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.vecMulVec (maxEntVec ι) (star (maxEntVec ι))

omit [Fintype κ] in
theorem maxEntProj_posSemidef [DecidableEq ι] : (maxEntProj ι).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (maxEntVec ι)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem blockSlice_maxEntProj [DecidableEq ι] (i j : ι) :
    blockSlice (maxEntProj ι) i j = Matrix.single i j (1 : ℂ) := by
  ext i' j'
  simp only [blockSlice_apply, maxEntProj, Matrix.vecMulVec_apply, Pi.star_apply, maxEntVec,
    Matrix.single]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- The Choi–Jamiołkowski matrix `J(Φ) = (id_{M_ι} ⊗ Φ)(|Ω⟩⟨Ω|) ∈ M_{ι × κ}(ℂ)`. -/
def choiMatrix [DecidableEq ι] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  liftLeft ι Φ (maxEntProj ι)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem choiMatrix_apply [DecidableEq ι] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (i j : ι) (k₁ k₂ : κ) :
    choiMatrix Φ (i, k₁) (j, k₂) = Φ (Matrix.single i j (1 : ℂ)) k₁ k₂ := by
  simp [choiMatrix]

omit [Fintype κ] in
theorem matrix_eq_sum_single [DecidableEq ι] (X : Matrix ι ι ℂ) :
    X = ∑ i : ι, ∑ j : ι, X i j • Matrix.single i j (1 : ℂ) := by
  ext i' j'
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single j']
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ j')).elim
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · intro h; exact (h (Finset.mem_univ i')).elim

omit [Fintype κ] in
/-- Linear Choi inversion formula: `Φ(X)_{k₁, k₂} = ∑_{i, j} X_{i, j} J(Φ)_{(i, k₁), (j, k₂)}`. -/
theorem apply_eq_sum_choiMatrix [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix ι ι ℂ) (k₁ k₂ : κ) :
    Φ X k₁ k₂ = ∑ i : ι, ∑ j : ι, X i j * choiMatrix Φ (i, k₁) (j, k₂) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, LinearMap.map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    choiMatrix_apply]

/-- Trace-preservation characterization via the Choi matrix: `Φ` is trace-preserving iff
`Tr_B(J(Φ)) = I_A`. -/
theorem isTracePreserving_iff_partialTraceRight_choiMatrix [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    IsTracePreserving Φ ↔ partialTraceRight (choiMatrix Φ) = 1 := by
  have hsingle_tr : ∀ i j : ι, (Matrix.single i j (1 : ℂ)).trace = (1 : Matrix ι ι ℂ) i j := by
    intro i j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro h; exact (h (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun i' _ => ?_
      by_cases hi : i = i'
      · subst hi; simp [Ne.symm hij]
      · simp [hi]
  constructor
  · intro hTP
    ext i j
    calc partialTraceRight (choiMatrix Φ) i j
        = ∑ k : κ, Φ (Matrix.single i j (1 : ℂ)) k k := by simp
      _ = (Φ (Matrix.single i j (1 : ℂ))).trace := rfl
      _ = (Matrix.single i j (1 : ℂ)).trace := hTP _
      _ = (1 : Matrix ι ι ℂ) i j := hsingle_tr i j
  · intro hJ X
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, LinearMap.map_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have htr_ij : ∀ i j : ι, (Φ (Matrix.single i j (1 : ℂ))).trace = (1 : Matrix ι ι ℂ) i j := by
      intro i j
      rw [← hJ]
      simp [Matrix.trace, Matrix.diag_apply]
    simp_rw [htr_ij]
    simp only [Matrix.one_apply, Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ i)).elim

/-- Operators in Kraus operator-sum form `X ↦ ∑ r, K r * X * (K r)ᴴ`. -/
def krausSuperop {α : Type*} [Fintype α] (K : α → Matrix κ ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := ∑ r : α, K r * X * (K r)ᴴ
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    dsimp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype κ] in
@[simp]
theorem krausSuperop_apply {α : Type*} [Fintype α] (K : α → Matrix κ ι ℂ) (X : Matrix ι ι ℂ) :
    krausSuperop K X = ∑ r : α, K r * X * (K r)ᴴ := rfl

omit [Fintype κ] in
/-- Ancilla lift of a Kraus superoperator equals Kraus conjugation by `I_β ⊗ K_r`. -/
theorem liftLeft_krausSuperop {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (K : α → Matrix κ ι ℂ) (M : Matrix (β × ι) (β × ι) ℂ) :
    liftLeft β (krausSuperop K) M =
      ∑ r : α, ((1 : Matrix β β ℂ) ⊗ₖ K r) * M * ((1 : Matrix β β ℂ) ⊗ₖ K r)ᴴ := by
  ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
  simp only [liftLeft_apply, krausSuperop_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, blockSlice_apply]
  have hR :
      (∑ b' : β, ∑ j : ι,
        (∑ b'' : β, ∑ i : ι, (if b₁ = b'' then (1 : ℂ) else 0) * K r k₁ i * M (b'', i) (b', j)) *
          star ((if b₂ = b' then (1 : ℂ) else 0) * K r k₂ j)) =
      ∑ j : ι, (∑ i : ι, K r k₁ i * M (b₁, i) (b₂, j)) * star (K r k₂ j) := by
    rw [Finset.sum_eq_single b₂]
    · simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b'' _ hb''; simp [Ne.symm hb'']
      · intro h; exact (h (Finset.mem_univ b₁)).elim
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro h; exact (h (Finset.mem_univ b₂)).elim
  exact hR.symm

/-- Every Kraus operator-sum map `X ↦ ∑ r, K r * X * (K r)ᴴ` is completely positive. -/
theorem isCompletelyPositive_krausSuperop {α : Type*} [Fintype α]
    (K : α → Matrix κ ι ℂ) :
    IsCompletelyPositive (krausSuperop K) := by
  intro n M hM
  rw [liftLeft_krausSuperop]
  exact Matrix.posSemidef_sum Finset.univ fun r _ =>
    hM.mul_mul_conjTranspose_same ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ K r)

/-- Choi's necessity direction: every completely positive map has a positive-semidefinite
Choi matrix. -/
theorem IsCompletelyPositive.choiMatrix_posSemidef [DecidableEq ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCompletelyPositive Φ) :
    (choiMatrix Φ).PosSemidef :=
  hΦ.liftLeft_posSemidef maxEntProj_posSemidef

/-- Choi's sufficiency direction: if `J(Φ)` is positive semidefinite, then `Φ` admits a Kraus
representation indexed by `ι × κ` (hence of Kraus rank at most `|ι| * |κ|`). -/
theorem exists_kraus_of_choiMatrix_posSemidef [DecidableEq ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hJ : (choiMatrix Φ).PosSemidef) :
    ∃ K : ι × κ → Matrix κ ι ℂ, Φ = krausSuperop K := by
  classical
  obtain ⟨S, hS⟩ := posSemidef_exists_mul_conjTranspose_self hJ
  let K : ι × κ → Matrix κ ι ℂ := fun r => Matrix.of fun k i => S (i, k) r
  refine ⟨K, ?_⟩
  ext X k₁ k₂
  rw [apply_eq_sum_choiMatrix Φ X k₁ k₂, hS]
  simp only [krausSuperop_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K,
    Matrix.of_apply]
  calc ∑ i : ι, ∑ j : ι, X i j * ∑ r : ι × κ, S (i, k₁) r * star (S (j, k₂) r)
      = ∑ i : ι, ∑ j : ι, ∑ r : ι × κ, (S (i, k₁) r * X i j) * star (S (j, k₂) r) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ i : ι, ∑ r : ι × κ, ∑ j : ι, (S (i, k₁) r * X i j) * star (S (j, k₂) r) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : ι × κ, ∑ i : ι, ∑ j : ι, (S (i, k₁) r * X i j) * star (S (j, k₂) r) :=
          Finset.sum_comm
    _ = ∑ r : ι × κ, ∑ j : ι, (∑ i : ι, S (i, k₁) r * X i j) * star (S (j, k₂) r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

/-- **Choi's Theorem (1975)**: a linear map `Φ : M_ι(ℂ) → M_κ(ℂ)` is completely positive if and
only if its Choi matrix `J(Φ)` is positive semidefinite. -/
theorem isCompletelyPositive_iff_choiMatrix_posSemidef [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef := by
  refine ⟨IsCompletelyPositive.choiMatrix_posSemidef, fun hJ => ?_⟩
  obtain ⟨K, rfl⟩ := exists_kraus_of_choiMatrix_posSemidef hJ
  exact isCompletelyPositive_krausSuperop K

/-- **Choi–Kraus Representation Theorem (Choi 1975)**: a linear map `Φ : M_ι(ℂ) → M_κ(ℂ)` is
completely positive if and only if it admits a finite Kraus representation `Φ(X) = ∑_{s < r} K_s X K_sᴴ`
(with `r ≤ |ι| * |κ|`). -/
theorem isCompletelyPositive_iff_exists_kraus
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    IsCompletelyPositive Φ ↔
      ∃ (r : ℕ) (K : Fin r → Matrix κ ι ℂ),
        r ≤ Fintype.card ι * Fintype.card κ ∧ ∀ X, Φ X = ∑ s : Fin r, K s * X * (K s)ᴴ := by
  classical
  constructor
  · intro hΦ
    obtain ⟨K₀, hK₀⟩ := exists_kraus_of_choiMatrix_posSemidef hΦ.choiMatrix_posSemidef
    let r : ℕ := Fintype.card (ι × κ)
    let e : Fin r ≃ ι × κ := (Fintype.equivFin (ι × κ)).symm
    refine ⟨r, fun s => K₀ (e s), ?_, fun X => ?_⟩
    · dsimp [r]
      rw [Fintype.card_prod]
    · rw [hK₀, krausSuperop_apply, ← Equiv.sum_comp e (fun p => K₀ p * X * (K₀ p)ᴴ)]
  · rintro ⟨r, K, _, hK⟩
    have hEq : Φ = krausSuperop K := by
      ext X k₁ k₂
      rw [hK X, krausSuperop_apply]
    rw [hEq]
    exact isCompletelyPositive_krausSuperop K

/-- Kraus trace-preservation completeness relation: `krausSuperop K` is trace-preserving if and
only if `∑ r, (K r)ᴴ * K r = 1`. -/
theorem isTracePreserving_krausSuperop_iff {α : Type*} [Fintype α] [DecidableEq ι]
    (K : α → Matrix κ ι ℂ) :
    IsTracePreserving (krausSuperop K) ↔ ∑ r : α, (K r)ᴴ * K r = 1 := by
  have htr_id : ∀ X : Matrix ι ι ℂ,
      (krausSuperop K X).trace = ((∑ r : α, (K r)ᴴ * K r) * X).trace := by
    intro X
    rw [krausSuperop_apply, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  constructor
  · intro hTP
    ext i j
    let M : Matrix ι ι ℂ := ∑ r : α, (K r)ᴴ * K r
    have hMij : (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [Ne.symm hi']
      · intro h; exact (h (Finset.mem_univ i)).elim
    have h1ij : (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix ι ι ℂ) i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hj : j = l
        · subst hj; simp [hij]
        · simp [hj]
    have hEq := (htr_id (Matrix.single j i (1 : ℂ))).symm.trans (hTP (Matrix.single j i (1 : ℂ)))
    change (M * Matrix.single j i (1 : ℂ)).trace = (Matrix.single j i (1 : ℂ)).trace at hEq
    rwa [hMij, h1ij] at hEq
  · intro hsum X
    rw [htr_id X, hsum, one_mul]

end ChoiKrausTheorem

/-! ## Quantum channels (completely positive trace-preserving maps) -/

section QuantumChannels

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Every completely positive map is `⋆`-preserving: `Φ(Xᴴ) = (Φ(X))ᴴ`. -/
theorem IsCompletelyPositive.map_conjTranspose
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCompletelyPositive Φ)
    (X : Matrix ι ι ℂ) :
    Φ Xᴴ = (Φ X)ᴴ := by
  obtain ⟨r, K, _, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  rw [hK Xᴴ, hK X, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Every completely positive map preserves Hermiticity. -/
theorem IsCompletelyPositive.isHermitian
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCompletelyPositive Φ)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    (Φ X).IsHermitian := by
  rw [Matrix.IsHermitian, ← hΦ.map_conjTranspose, hX.eq]

/-- A finite-dimensional quantum channel: a completely positive, trace-preserving (CPTP)
linear map `M_ι(ℂ) → M_κ(ℂ)`. -/
structure QuantumChannel (ι κ : Type*) [Fintype ι] [Fintype κ] where
  map : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ
  cp : IsCompletelyPositive map
  tp : IsTracePreserving map

namespace QuantumChannel

instance : CoeFun (QuantumChannel ι κ) (fun _ => Matrix ι ι ℂ → Matrix κ κ ℂ) where
  coe Φ := Φ.map

@[ext]
theorem ext {Φ Ψ : QuantumChannel ι κ} (h : ∀ X, Φ X = Ψ X) : Φ = Ψ := by
  cases Φ; cases Ψ
  congr 1
  exact LinearMap.ext h

theorem isPositiveMap (Φ : QuantumChannel ι κ) : IsPositiveMap Φ.map :=
  Φ.cp.isPositiveMap

theorem posSemidef (Φ : QuantumChannel ι κ) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (Φ X).PosSemidef :=
  Φ.isPositiveMap hX

theorem map_conjTranspose (Φ : QuantumChannel ι κ) (X : Matrix ι ι ℂ) :
    Φ Xᴴ = (Φ X)ᴴ :=
  Φ.cp.map_conjTranspose X

theorem isHermitian (Φ : QuantumChannel ι κ) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    (Φ X).IsHermitian :=
  Φ.cp.isHermitian hX

@[simp]
theorem trace_apply (Φ : QuantumChannel ι κ) (X : Matrix ι ι ℂ) :
    (Φ X).trace = X.trace :=
  Φ.tp X

/-- Action of a CPTP quantum channel on a `DensityMatrix`. -/
def applyDensity (Φ : QuantumChannel ι κ) (ρ : DensityMatrix ι) : DensityMatrix κ where
  mat := Φ ρ.mat
  posSemidef := Φ.posSemidef ρ.posSemidef
  trace_one := by rw [Φ.trace_apply, ρ.trace_one]

@[simp]
theorem applyDensity_mat (Φ : QuantumChannel ι κ) (ρ : DensityMatrix ι) :
    (Φ.applyDensity ρ).mat = Φ ρ.mat := rfl

/-- The identity quantum channel on `M_ι(ℂ)`. -/
def id (ι : Type*) [Fintype ι] : QuantumChannel ι ι where
  map := LinearMap.id
  cp := by
    intro n M hM
    have hEq : liftLeft (Fin n) (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) M = M := by
      ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      rfl
    rwa [hEq]
  tp := fun _ => rfl

/-- Composition `Ψ ∘ Φ` of two quantum channels. -/
def comp (Ψ : QuantumChannel κ μ) (Φ : QuantumChannel ι κ) : QuantumChannel ι μ where
  map := Ψ.map.comp Φ.map
  cp := by
    intro n M hM
    have hEq :
        liftLeft (Fin n) (Ψ.map.comp Φ.map) M =
          liftLeft (Fin n) Ψ.map (liftLeft (Fin n) Φ.map M) := by
      ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
      have hblk :
          blockSlice (liftLeft (Fin n) Φ.map M) a₁ a₂ = Φ.map (blockSlice M a₁ a₂) := by
        ext k₁ k₂
        rfl
      simp [hblk]
    rw [hEq]
    exact Ψ.cp n (Φ.cp n hM)
  tp := fun X => by
    change (Ψ (Φ X)).trace = X.trace
    rw [Ψ.trace_apply, Φ.trace_apply]

/-- Unitary conjugation channel `X ↦ U X Uᴴ`. -/
def conjUnitary [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    QuantumChannel ι ι where
  map := krausSuperop (fun _ : Unit => U)
  cp := isCompletelyPositive_krausSuperop _
  tp := by
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    rw [isTracePreserving_krausSuperop_iff]
    simp [hUU]

/-- Right partial trace `Tr_B : M_{ι × κ}(ℂ) → M_ι(ℂ)` as a quantum channel. -/
def ofPartialTraceRight (ι κ : Type*) [Fintype ι] [Fintype κ] :
    QuantumChannel (ι × κ) ι where
  map := partialTraceRightLin
  cp := by
    classical
    let K : κ → Matrix ι (ι × κ) ℂ := fun k₀ =>
      Matrix.of fun i p => if i = p.1 ∧ p.2 = k₀ then 1 else 0
    have hEq : (partialTraceRightLin : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix ι ι ℂ) =
        krausSuperop K := by
      ext M i₁ i₂
      simp only [partialTraceRightLin_apply, partialTraceRight_apply, krausSuperop_apply,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, K,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun k₀ _ => ?_
      rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single k₀]
        · simp only [and_self, ↓reduceIte, star_one, mul_one]
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single k₀]
            · simp
            · intro k' _ hk'; simp [hk']
            · intro h; exact (h (Finset.mem_univ k₀)).elim
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun k' _ => ?_
            simp [Ne.symm hi']
          · intro h; exact (h (Finset.mem_univ i₁)).elim
        · intro k' _ hk'; simp [hk']
        · intro h; exact (h (Finset.mem_univ k₀)).elim
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun k' _ => ?_
        simp [Ne.symm hi']
      · intro h; exact (h (Finset.mem_univ i₂)).elim
    rw [hEq]
    exact isCompletelyPositive_krausSuperop K
  tp := trace_partialTraceRight

/-- Left partial trace `Tr_A : M_{ι × κ}(ℂ) → M_κ(ℂ)` as a quantum channel. -/
def ofPartialTraceLeft (ι κ : Type*) [Fintype ι] [Fintype κ] :
    QuantumChannel (ι × κ) κ where
  map := partialTraceLeftLin
  cp := by
    classical
    let K : ι → Matrix κ (ι × κ) ℂ := fun i₀ =>
      Matrix.of fun k p => if p.1 = i₀ ∧ k = p.2 then 1 else 0
    have hEq : (partialTraceLeftLin : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix κ κ ℂ) =
        krausSuperop K := by
      ext M k₁ k₂
      simp only [partialTraceLeftLin_apply, partialTraceLeft_apply, krausSuperop_apply,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, K,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single k₂]
        · simp only [and_self, ↓reduceIte, star_one, mul_one]
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single k₁]
            · simp
            · intro k' _ hk'; simp [Ne.symm hk']
            · intro h; exact (h (Finset.mem_univ k₁)).elim
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun k' _ => ?_
            simp [hi']
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        · intro k' _ hk'; simp [Ne.symm hk']
        · intro h; exact (h (Finset.mem_univ k₂)).elim
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun k' _ => ?_
        simp [hi']
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hEq]
    exact isCompletelyPositive_krausSuperop K
  tp := trace_partialTraceLeft

end QuantumChannel

end QuantumChannels

end TruthMines.Core.InformationTheory.Quantum
