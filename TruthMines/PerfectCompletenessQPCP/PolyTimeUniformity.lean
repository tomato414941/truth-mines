module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
public import TruthMines.PerfectCompletenessQPCP.UniformGateCompiler

/-!
# Polynomial-Time `TM2` Uniformity of `compileGateNonAdaptive` and Uniform `QPCP` Classes

Establishes genuine polynomial-time circuit generation (`Turing.TM2ComputableInPolyTime`) for the
concrete elementary-gate non-adaptive compiler `compileGateNonAdaptive` (over `UnivGate` =
`{H, S, S†, T, T†, X, Z, CNOT, Toffoli}`), and formalizes Buhrman, Helsen, and Weggemans's
`P`-uniform perfect-completeness complexity classes (`Definitions 5 & 5a`, *Quantum* **9**, 1791
(2025), `arXiv:2403.04841v3`, p. 13) over bitstring promise problems `PromiseProblem (List Bool)`.

Every `Turing.FinTM2` constructed in this module uses genuine finite stack alphabets
(`[∀ k, Fintype (Γ k)]`) on all internal stacks.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCompletenessQPCP

open scoped BigOperators
open Turing StateTransition

/-! ## 1. `EvalsToInTime`, Output-Length Polynomials, and Submachine Embedding for `FinTM2` -/

lemma poly_eval_mono (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    P.eval m ≤ P.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

def evalsTo_seq {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    (h₁ : EvalsTo f a (some b)) (h₂ : EvalsTo f b c) : EvalsTo f a c :=
  EvalsTo.trans f a b c h₁ h₂

@[simp]
lemma flip_bind_none {σ : Type*} (f : σ → Option σ) :
    (flip bind f) (none : Option σ) = none := rfl

@[simp]
lemma flip_bind_some {σ : Type*} (f : σ → Option σ) (c : σ) :
    (flip bind f) (some c) = f c := rfl

lemma iterate_flip_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] (none : Option σ) = none := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, flip_bind_none, ih]

/-- Maximum number of `push` operations executed along any branch of a single `TM2.Stmt`. -/
def stmtMaxPush {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPush q
  | .peek _ _ q => stmtMaxPush q
  | .pop _ _ q => stmtMaxPush q
  | .load _ q => stmtMaxPush q
  | .branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [Turing.TM2.stepAux, stmtMaxPush]
      refine le_trans (ih v (Function.update S k' (f v :: S k'))) ?_
      by_cases hk : k = k'
      · subst hk; simp [Function.update]; omega
      · simp only [Function.update_of_ne hk]; omega
  | peek k' f q ih =>
      simpa only [Turing.TM2.stepAux, stmtMaxPush] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [Turing.TM2.stepAux, stmtMaxPush]
      refine le_trans (ih (f v (S k').head?) (Function.update S k' (S k').tail)) ?_
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail]; omega
      · simp [Function.update, hk]
  | load a q ih =>
      simpa only [Turing.TM2.stepAux, stmtMaxPush] using ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      cases hfv : f v <;> simp only [Turing.TM2.stepAux, stmtMaxPush, hfv, cond]
      · exact le_trans (ih₂ v S) (by omega)
      · exact le_trans (ih₁ v S) (by omega)
  | goto _ => simp [Turing.TM2.stepAux, stmtMaxPush]
  | halt => simp [Turing.TM2.stepAux, stmtMaxPush]

/-- Maximum stack pushes in one transition step of `tm : FinTM2`. -/
def tmMaxPush (tm : FinTM2) : ℕ :=
  @Finset.sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin) fun l : tm.Λ => stmtMaxPush (tm.m l)

lemma stmtMaxPush_le_tmMaxPush (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPush (tm.m l) ≤ tmMaxPush tm :=
  @Finset.le_sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin)
    (fun l : tm.Λ => stmtMaxPush (tm.m l)) l (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma iterate_step_stk_length_le (tm : FinTM2) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + n * tmMaxPush tm
  | 0, c, c', h, k => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
  | n + 1, c, c', h, k => by
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      rcases hc : c.l with _ | l
      · have hstep : tm.step c = none := by
          cases c; simp at hc; subst hc; rfl
        rw [hstep, iterate_flip_bind_none] at h
        cases h
      · have hstep : tm.step c = some (Turing.TM2.stepAux (tm.m l) c.var c.stk) := by
          cases c; simp at hc; subst hc; rfl
        rw [hstep] at h
        have ih := iterate_step_stk_length_le tm n _ c' h k
        have h1 := stepAux_stk_length_le (tm.m l) c.var c.stk k
        have h2 := stmtMaxPush_le_tmMaxPush tm l
        calc
          (c'.stk k).length
              ≤ ((Turing.TM2.stepAux (tm.m l) c.var c.stk).stk k).length + n * tmMaxPush tm := ih
          _ ≤ ((c.stk k).length + tmMaxPush tm) + n * tmMaxPush tm := by omega
          _ = (c.stk k).length + (n + 1) * tmMaxPush tm := by ring

/-- Polynomial bounding `(eb (f a)).length` in terms of `(ea a).length` for any
`hf : TM2ComputableInPolyTime ea eb f`. -/
noncomputable def outLenPoly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (hf : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (tmMaxPush hf.tm) * hf.time

lemma tm2ComputableInPolyTime_output_length_le
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (outLenPoly hf).eval (ea a).length := by
  have hout := hf.outputsFun a
  have hstk := iterate_step_stk_length_le hf.tm hout.steps
    (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a)))
    (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a))))
    hout.evals_in_steps hf.tm.k₁
  have hhalt : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk hf.tm.k₁).length =
      (eb (f a)).length := by
    simp [haltList]
  have hinit : ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk hf.tm.k₁).length ≤
      (ea a).length := by
    let _ := hf.tm.kDecidableEq
    by_cases hk : hf.tm.k₁ = hf.tm.k₀
    · rw [hk]; simp [initList]
    · simp [initList, hk]
  have hsteps : hout.steps ≤ hf.time.eval (ea a).length := hout.steps_le_m
  rw [hhalt] at hstk
  simp only [outLenPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  calc
    (eb (f a)).length
        ≤ ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk hf.tm.k₁).length +
            hout.steps * tmMaxPush hf.tm := hstk
    _ ≤ (ea a).length + (hf.time.eval (ea a).length) * tmMaxPush hf.tm :=
        Nat.add_le_add hinit (Nat.mul_le_mul_right _ hsteps)
    _ = (ea a).length + tmMaxPush hf.tm * hf.time.eval (ea a).length := by ring

/-! ## 2. Dependent Stack Sum (`sumΓ`, `sumStk`) and Submachine Simulation -/

@[simp]
lemma initList_stk_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk tm.k₀ = s := by
  simp [initList]

@[simp]
lemma initList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₀)) {k : tm.K} (h : k ≠ tm.k₀) :
    (initList tm s).stk k = [] := by
  simp [initList, h]

@[simp]
lemma haltList_stk_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

@[simp]
lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (h : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  simp [haltList, h]

/-- Reducible sum alphabet across `K₁ ⊕ K₂` so `(sumΓ Γ₁ Γ₂) (Sum.inl k)` is definitionally `Γ₁ k`
at `implicit` transparency. -/
abbrev sumΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : K₁ ⊕ K₂ → Type
  | Sum.inl k => Γ₁ k
  | Sum.inr k => Γ₂ k

/-- Dependent stack-collection combination across `K₁ ⊕ K₂`. -/
def sumStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    ∀ k : K₁ ⊕ K₂, List (sumΓ Γ₁ Γ₂ k)
  | Sum.inl k => S₁ k
  | Sum.inr k => S₂ k

@[simp]
lemma sumStk_inl {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₁) :
    sumStk S₁ S₂ (Sum.inl k) = S₁ k := rfl

@[simp]
lemma sumStk_inr {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₂) :
    sumStk S₁ S₂ (Sum.inr k) = S₂ k := rfl

@[simp]
lemma sumStk_update_inl {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₁) (v : List (Γ₁ k)) :
    Function.update (sumStk S₁ S₂) (Sum.inl k) v = sumStk (Function.update S₁ k v) S₂ := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [Function.update]
      · simp [Function.update, h]
  | inr k' => simp [Function.update]

@[simp]
lemma sumStk_update_inr {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₂) (v : List (Γ₂ k)) :
    Function.update (sumStk S₁ S₂) (Sum.inr k) v = sumStk S₁ (Function.update S₂ k v) := by
  funext x
  cases x with
  | inl k' => simp [Function.update]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [Function.update]
      · simp [Function.update, h]

/-- Lift a `TM2.Stmt` on `(K₁, Γ₁, Λ₁, σ₁)` to `(K₁ ⊕ K₂, sumΓ Γ₁ Γ₂, Λ, σ₁ × σ₂)`,
redirecting `halt` to `goto (fun _ => doneΛ)`. -/
def embedStmtL {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    {Λ₁ Λ σ₁ σ₂ : Type} (injΛ : Λ₁ → Λ) (doneΛ : Λ) :
    Turing.TM2.Stmt Γ₁ Λ₁ σ₁ → Turing.TM2.Stmt (sumΓ Γ₁ Γ₂) Λ (σ₁ × σ₂)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (embedStmtL injΛ doneΛ q)
  | .peek k f q => .peek (Sum.inl k) (fun v x => (f v.1 x, v.2)) (embedStmtL injΛ doneΛ q)
  | .pop k f q => .pop (Sum.inl k) (fun v x => (f v.1 x, v.2)) (embedStmtL injΛ doneΛ q)
  | .load a q => .load (fun v => (a v.1, v.2)) (embedStmtL injΛ doneΛ q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f v.1) (embedStmtL injΛ doneΛ q₁) (embedStmtL injΛ doneΛ q₂)
  | .goto f => .goto (fun v => injΛ (f v.1))
  | .halt => .goto (fun _ => doneΛ)

lemma stepAux_embedStmtL {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ σ₁ σ₂ : Type}
    (injΛ : Λ₁ → Λ) (doneΛ : Λ) (q : Turing.TM2.Stmt Γ₁ Λ₁ σ₁)
    (v₁ : σ₁) (v₂ : σ₂) (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    Turing.TM2.stepAux (embedStmtL injΛ doneΛ q) (v₁, v₂) (sumStk S₁ S₂) =
      { l := Option.casesOn (Turing.TM2.stepAux q v₁ S₁).l (some doneΛ) (fun l' => some (injΛ l'))
        var := ((Turing.TM2.stepAux q v₁ S₁).var, v₂)
        stk := sumStk (Turing.TM2.stepAux q v₁ S₁).stk S₂ } := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      rw [sumStk_inl, sumStk_update_inl]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      rw [sumStk_inl]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      rw [sumStk_inl, sumStk_update_inl]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load a q ih =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      exact ih (a v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      cases f v₁ <;> [exact ih₂ v₁ S₁; exact ih₁ v₁ S₁]
  | goto _ => rfl
  | halt => rfl

lemma evalsTo_embedStmtL (sub : FinTM2)
    {K₂ : Type} [DecidableEq K₂] {Γ₂ : K₂ → Type} {Λ σ₂ : Type}
    (M : Λ → Turing.TM2.Stmt (sumΓ sub.Γ Γ₂) Λ (sub.σ × σ₂))
    (injΛ : sub.Λ → Λ) (doneΛ : Λ)
    (hM : ∀ l : sub.Λ, M (injΛ l) = embedStmtL injΛ doneΛ (sub.m l)) :
    ∀ (n : ℕ) (c c_end : Turing.TM2.Cfg sub.Γ sub.Λ sub.σ) (v₂ : σ₂) (S₂ : ∀ k, List (Γ₂ k)),
      c_end.l = none →
      (flip bind (Turing.TM2.step sub.m))^[n] (some c) = some c_end →
      (flip bind (Turing.TM2.step M))^[n]
        (some { l := Option.casesOn c.l (some doneΛ) (fun l => some (injΛ l))
                var := (c.var, v₂)
                stk := sumStk c.stk S₂ }) =
      some { l := some doneΛ, var := (c_end.var, v₂), stk := sumStk c_end.stk S₂ }
  | 0, c, c_end, v₂, S₂, hend, h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp [hend]
  | n + 1, ⟨none, v₁, S₁⟩, c_end, v₂, S₂, _, h => by
      let _ := sub.kDecidableEq
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hnone : Turing.TM2.step sub.m ⟨none, v₁, S₁⟩ = none := rfl
      rw [hnone, iterate_flip_bind_none] at h
      cases h
  | n + 1, ⟨some l, v₁, S₁⟩, c_end, v₂, S₂, hend, h => by
      let _ := sub.kDecidableEq
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hstep : Turing.TM2.step sub.m ⟨some l, v₁, S₁⟩ =
          some (Turing.TM2.stepAux (sub.m l) v₁ S₁) := rfl
      rw [hstep] at h
      rw [Function.iterate_succ_apply, flip_bind_some]
      dsimp only [Turing.TM2.step]
      rw [hM l, stepAux_embedStmtL injΛ doneΛ (sub.m l) v₁ v₂ S₁ S₂]
      exact evalsTo_embedStmtL sub M injΛ doneΛ hM n _ c_end v₂ S₂ hend h

/-- Lift a `TM2.Stmt` on `(K₂, Γ₂, Λ₂, σ₂)` to `(K₁ ⊕ K₂, sumΓ Γ₁ Γ₂, Λ, σ₁ × σ₂)`,
redirecting `halt` to `goto (fun _ => doneΛ)`. -/
def embedStmtR {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    {Λ₂ Λ σ₁ σ₂ : Type} (injΛ : Λ₂ → Λ) (doneΛ : Λ) :
    Turing.TM2.Stmt Γ₂ Λ₂ σ₂ → Turing.TM2.Stmt (sumΓ Γ₁ Γ₂) Λ (σ₁ × σ₂)
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (embedStmtR injΛ doneΛ q)
  | .peek k f q => .peek (Sum.inr k) (fun v x => (v.1, f v.2 x)) (embedStmtR injΛ doneΛ q)
  | .pop k f q => .pop (Sum.inr k) (fun v x => (v.1, f v.2 x)) (embedStmtR injΛ doneΛ q)
  | .load a q => .load (fun v => (v.1, a v.2)) (embedStmtR injΛ doneΛ q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f v.2) (embedStmtR injΛ doneΛ q₁) (embedStmtR injΛ doneΛ q₂)
  | .goto f => .goto (fun v => injΛ (f v.2))
  | .halt => .goto (fun _ => doneΛ)

lemma stepAux_embedStmtR {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₂ Λ σ₁ σ₂ : Type}
    (injΛ : Λ₂ → Λ) (doneΛ : Λ) (q : Turing.TM2.Stmt Γ₂ Λ₂ σ₂)
    (v₁ : σ₁) (v₂ : σ₂) (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    Turing.TM2.stepAux (embedStmtR injΛ doneΛ q) (v₁, v₂) (sumStk S₁ S₂) =
      { l := Option.casesOn (Turing.TM2.stepAux q v₂ S₂).l (some doneΛ) (fun l' => some (injΛ l'))
        var := (v₁, (Turing.TM2.stepAux q v₂ S₂).var)
        stk := sumStk S₁ (Turing.TM2.stepAux q v₂ S₂).stk } := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      rw [sumStk_inr, sumStk_update_inr]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      rw [sumStk_inr]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      rw [sumStk_inr, sumStk_update_inr]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load a q ih =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      exact ih (a v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      cases f v₂ <;> [exact ih₂ v₂ S₂; exact ih₁ v₂ S₂]
  | goto _ => rfl
  | halt => rfl

lemma evalsTo_embedStmtR (sub : FinTM2)
    {K₁ : Type} [DecidableEq K₁] {Γ₁ : K₁ → Type} {Λ σ₁ : Type}
    (M : Λ → Turing.TM2.Stmt (sumΓ Γ₁ sub.Γ) Λ (σ₁ × sub.σ))
    (injΛ : sub.Λ → Λ) (doneΛ : Λ)
    (hM : ∀ l : sub.Λ, M (injΛ l) = embedStmtR injΛ doneΛ (sub.m l)) :
    ∀ (n : ℕ) (c c_end : Turing.TM2.Cfg sub.Γ sub.Λ sub.σ) (v₁ : σ₁) (S₁ : ∀ k, List (Γ₁ k)),
      c_end.l = none →
      (flip bind (Turing.TM2.step sub.m))^[n] (some c) = some c_end →
      (flip bind (Turing.TM2.step M))^[n]
        (some { l := Option.casesOn c.l (some doneΛ) (fun l => some (injΛ l))
                var := (v₁, c.var)
                stk := sumStk S₁ c.stk }) =
      some { l := some doneΛ, var := (v₁, c_end.var), stk := sumStk S₁ c_end.stk }
  | 0, c, c_end, v₁, S₁, hend, h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp [hend]
  | n + 1, ⟨none, v₂, S₂⟩, c_end, v₁, S₁, _, h => by
      let _ := sub.kDecidableEq
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hnone : Turing.TM2.step sub.m ⟨none, v₂, S₂⟩ = none := rfl
      rw [hnone, iterate_flip_bind_none] at h
      cases h
  | n + 1, ⟨some l, v₂, S₂⟩, c_end, v₁, S₁, hend, h => by
      let _ := sub.kDecidableEq
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hstep : Turing.TM2.step sub.m ⟨some l, v₂, S₂⟩ =
          some (Turing.TM2.stepAux (sub.m l) v₂ S₂) := rfl
      rw [hstep] at h
      rw [Function.iterate_succ_apply, flip_bind_some]
      dsimp only [Turing.TM2.step]
      rw [hM l, stepAux_embedStmtR injΛ doneΛ (sub.m l) v₁ v₂ S₁ S₂]
      exact evalsTo_embedStmtR sub M injΛ doneΛ hM n _ c_end v₁ S₁ hend h

/-! ## 3. Reusable Reversing Stack-Transfer Loop & General `compComputableInPolyTime` -/

/-- Generic 1-pass stack-pop-and-mapped-push loop statement transferring `k_src` onto `k_dst`
in reverse order using an `Option (Γ k_dst)` scratch slot in `σ`. -/
def revTransferStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_src k_dst : K) (mapFn : Γ k_src → Γ k_dst) (dflt : Γ k_dst)
    (getOpt : σ → Option (Γ k_dst)) (setOpt : σ → Option (Γ k_dst) → σ)
    (lbl nextLbl : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_src (fun v x => setOpt v (x.map mapFn))
    (.branch (fun v => (getOpt v).isSome)
      (.push k_dst (fun v => (getOpt v).getD dflt)
        (.load (fun v => setOpt v none) (.goto fun _ => lbl)))
      (.load (fun v => setOpt v none) (.goto fun _ => nextLbl)))

lemma revTransfer_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ)
    (k_src k_dst : K) (hne : k_src ≠ k_dst)
    (mapFn : Γ k_src → Γ k_dst) (dflt : Γ k_dst)
    (getOpt : σ → Option (Γ k_dst)) (setOpt : σ → Option (Γ k_dst) → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lbl nextLbl : Λ)
    (hM : M lbl = revTransferStmt k_src k_dst mapFn dflt getOpt setOpt lbl nextLbl) :
    ∀ (xs : List (Γ k_src)) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
        some ⟨some nextLbl, v,
          Function.update (Function.update S k_src []) k_dst
            ((xs.map mapFn).reverse ++ S k_dst)⟩
  | [], v, S, hv0, hS => by
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
        Turing.TM2.step, hM, revTransferStmt, Turing.TM2.stepAux, hS, List.head?_nil,
        Option.map_none, List.tail_nil, hget_set, Option.isSome_none, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
      congr 2
      funext k
      by_cases hkd : k = k_dst
      · subst hkd
        have hne' : k ≠ k_src := hne.symm
        simp [Function.update, hne']
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · simp [Function.update, hkd, hks]
  | x :: rest, v, S, hv0, hS => by
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega]
      rw [Function.iterate_succ_apply, flip_bind_some]
      simp only [Turing.TM2.step, hM, revTransferStmt, Turing.TM2.stepAux, hS,
        List.head?_cons, Option.map_some, List.tail_cons, hget_set, Option.isSome_some,
        cond, Option.getD_some, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      have hdst_unch : Function.update S k_src rest k_dst = S k_dst :=
        Function.update_of_ne hne.symm ..
      rw [hv_eq, hdst_unch]
      let S' := Function.update (Function.update S k_src rest) k_dst (mapFn x :: S k_dst)
      have hS'_src : S' k_src = rest := by
        dsimp [S']; rw [Function.update_of_ne hne, Function.update_self]
      have hS'_dst : S' k_dst = mapFn x :: S k_dst := Function.update_self ..
      change (flip bind (Turing.TM2.step M))^[rest.length + 1] (some ⟨some lbl, v, S'⟩) = _
      rw [revTransfer_evals M k_src k_dst hne mapFn dflt getOpt setOpt
        hget_set hset_set hset_get lbl nextLbl hM rest v S' hv0 hS'_src]
      congr 2
      funext k
      by_cases hkd : k = k_dst
      · subst hkd
        simp only [Function.update_self, hS'_dst, List.map_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · simp [S', Function.update, hkd, hks]

def compProg {βΓ : Type} [Inhabited βΓ]
    (tm₁ tm₂ : FinTM2) (out₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (in₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    (tm₁.Λ ⊕ Bool ⊕ tm₂.Λ ⊕ Unit) →
      Turing.TM2.Stmt (sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ)
        (tm₁.Λ ⊕ Bool ⊕ tm₂.Λ ⊕ Unit) ((tm₁.σ × Option βΓ) × tm₂.σ)
  | Sum.inl l₁ =>
      embedStmtL (Γ₂ := tm₂.Γ) (σ₂ := tm₂.σ) id (Sum.inr (Sum.inl false))
        (embedStmtL (Γ₂ := fun _ : Unit => βΓ) (σ₂ := Option βΓ) Sum.inl
          (Sum.inr (Sum.inl false)) (tm₁.m l₁))
  | Sum.inr (Sum.inl false) =>
      revTransferStmt
        (Γ := sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ)
        (Sum.inl (Sum.inl tm₁.k₁)) (Sum.inl (Sum.inr ())) out₁.toFun (default : βΓ)
        (fun v => v.1.2) (fun v o => ((v.1.1, o), v.2))
        (Sum.inr (Sum.inl false)) (Sum.inr (Sum.inl true))
  | Sum.inr (Sum.inl true) =>
      revTransferStmt
        (Γ := sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ)
        (Sum.inl (Sum.inr ())) (Sum.inr tm₂.k₀) in₂.invFun (in₂.invFun (default : βΓ))
        (fun v => v.1.2.map in₂.invFun)
        (fun v o => ((v.1.1, o.map in₂.toFun), v.2))
        (Sum.inr (Sum.inl true)) (Sum.inr (Sum.inr (Sum.inl tm₂.main)))
  | Sum.inr (Sum.inr (Sum.inl l₂)) =>
      embedStmtR (Γ₁ := sumΓ tm₁.Γ (fun _ : Unit => βΓ)) (σ₁ := tm₁.σ × Option βΓ)
        (fun l => Sum.inr (Sum.inr (Sum.inl l))) (Sum.inr (Sum.inr (Sum.inr ()))) (tm₂.m l₂)
  | Sum.inr (Sum.inr (Sum.inr ())) => .halt

abbrev compFinTM2 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    (tm₁ tm₂ : FinTM2) (out₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (in₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) : FinTM2 :=
  letI : DecidableEq tm₁.K := tm₁.kDecidableEq
  letI : Fintype tm₁.K := tm₁.kFin
  letI : Fintype tm₁.Λ := tm₁.ΛFin
  letI : Fintype tm₁.σ := tm₁.σFin
  letI : DecidableEq tm₂.K := tm₂.kDecidableEq
  letI : Fintype tm₂.K := tm₂.kFin
  letI : Fintype tm₂.Λ := tm₂.ΛFin
  letI : Fintype tm₂.σ := tm₂.σFin
  let Γ_all : ((tm₁.K ⊕ Unit) ⊕ tm₂.K) → Type :=
    sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ
  letI : Fintype (Γ_all (Sum.inl (Sum.inl tm₁.k₀))) := tm₁.Γk₀Fin
  { K := (tm₁.K ⊕ Unit) ⊕ tm₂.K
    k₀ := Sum.inl (Sum.inl tm₁.k₀)
    k₁ := Sum.inr tm₂.k₁
    Γ := Γ_all
    Λ := tm₁.Λ ⊕ Bool ⊕ tm₂.Λ ⊕ Unit
    main := Sum.inl tm₁.main
    σ := (tm₁.σ × Option βΓ) × tm₂.σ
    initialState := ((tm₁.initialState, none), tm₂.initialState)
    m := compProg tm₁ tm₂ out₁ in₂ }

/-- General polynomial-time composition of any two `TM2ComputableInPolyTime` functions across a
finite intermediate alphabet `βΓ`. -/
noncomputable def compComputableInPolyTime
    {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm := compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hf.time + (Polynomial.C 2 * outLenPoly hf + Polynomial.C 3) +
    hg.time.comp (outLenPoly hf)
  outputsFun a := by
    let _ : DecidableEq hf.tm.K := hf.tm.kDecidableEq
    let _ : DecidableEq hg.tm.K := hg.tm.kDecidableEq
    have out1 := hf.outputsFun a
    have out2 := hg.outputsFun (f a)
    let in1 : List (hf.tm.Γ hf.tm.k₀) := List.map hf.inputAlphabet.invFun (ea a)
    let midB : List βΓ := eb (f a)
    let mid1 : List (hf.tm.Γ hf.tm.k₁) := List.map hf.outputAlphabet.invFun midB
    let mid2 : List (hg.tm.Γ hg.tm.k₀) := List.map hg.inputAlphabet.invFun midB
    let outG : List (hg.tm.Γ hg.tm.k₁) := List.map hg.outputAlphabet.invFun (ec (g (f a)))
    let lbl2a : hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ ⊕ Unit := Sum.inr (Sum.inl false)
    let lbl2b : hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ ⊕ Unit := Sum.inr (Sum.inl true)
    let lblDone : hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ ⊕ Unit := Sum.inr (Sum.inr (Sum.inr ()))
    let emptyBuf : ∀ _ : Unit, List βΓ := fun _ => []
    let emptyG : ∀ k : hg.tm.K, List (hg.tm.Γ k) := fun _ => []
    let prog := compProg hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet
    have hinit_stk :
        (initList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1).stk =
          sumStk (sumStk (initList hf.tm in1).stk emptyBuf) emptyG := by
      funext k
      rcases k with (k₁ | _) | k₂
      · by_cases hk : k₁ = hf.tm.k₀
        · subst hk
          have h1 := initList_stk_eq
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk]
        · have hne : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠
              Sum.inl (Sum.inl hf.tm.k₀) := by simp [hk]
          have h1 := initList_stk_ne
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1 hne
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk, initList_stk_ne hf.tm in1 hk]
      · have hne : (Sum.inl (Sum.inr ()) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠
            Sum.inl (Sum.inl hf.tm.k₀) := by simp
        exact initList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1 hne
      · have hne : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠
            Sum.inl (Sum.inl hf.tm.k₀) := by simp
        exact initList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1 hne
    -- Phase 1: direct `k`-step induction tracking `hf.tm` on active configurations!
    have hsim1 : ∀ (k : ℕ) (ck : Turing.TM2.Cfg hf.tm.Γ hf.tm.Λ hf.tm.σ),
        (flip bind (Turing.TM2.step hf.tm.m))^[k] (some (initList hf.tm in1)) = some ck →
        (flip bind (Turing.TM2.step prog))^[k]
          (some { l := some (Sum.inl hf.tm.main)
                  var := ((hf.tm.initialState, none), hg.tm.initialState)
                  stk := sumStk (sumStk (initList hf.tm in1).stk emptyBuf) emptyG }) =
        some { l := Option.casesOn ck.l (some lbl2a) (fun l₁ => some (Sum.inl l₁))
               var := ((ck.var, none), hg.tm.initialState)
               stk := sumStk (sumStk ck.stk emptyBuf) emptyG } := by
      intro k
      induction k with
      | zero =>
          intro ck h0
          rw [Function.iterate_zero_apply] at h0
          injection h0 with h0'
          rw [← h0']; rfl
      | succ m ih =>
          intro ck hsucc
          rw [Nat.add_comm m 1, Function.iterate_add_apply] at hsucc
          rcases hfm : (flip bind (Turing.TM2.step hf.tm.m))^[m] (some (initList hf.tm in1))
              with _ | ⟨_ | lm, vm, Sm⟩
          · rw [hfm, Function.iterate_one, flip_bind_none] at hsucc; cases hsucc
          · rw [hfm, Function.iterate_one, flip_bind_some] at hsucc
            cases hsucc
          · have ihm := ih ⟨some lm, vm, Sm⟩ hfm
            rw [Nat.add_comm m 1, Function.iterate_add_apply, ihm,
              Function.iterate_one, flip_bind_some]
            rw [hfm, Function.iterate_one, flip_bind_some] at hsucc
            dsimp only [Turing.TM2.step] at hsucc ⊢
            injection hsucc with hck
            dsimp only [prog, compProg, lbl2a]
            rw [stepAux_embedStmtL (Γ₂ := hg.tm.Γ) (σ₂ := hg.tm.σ) id
                  (Sum.inr (Sum.inl false)) _
                  (vm, none) hg.tm.initialState (sumStk Sm emptyBuf) emptyG,
                stepAux_embedStmtL (Γ₂ := fun _ : Unit => βΓ) (σ₂ := Option βΓ) Sum.inl
                  (Sum.inr (Sum.inl false)) (hf.tm.m lm) vm none Sm emptyBuf,
                hck]
            cases ck.l <;> rfl
    have hp1 := hsim1 out1.steps (haltList hf.tm mid1) out1.evals_in_steps
    have hp1_pre := congrArg
      (fun S => (flip bind (Turing.TM2.step prog))^[out1.steps]
        (some { l := some (Sum.inl hf.tm.main)
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := S }))
      hinit_stk
    let hp1' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        (initList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1)
        (some { l := some lbl2a
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := sumStk (sumStk (haltList hf.tm mid1).stk emptyBuf) emptyG }) :=
      ⟨out1.steps, hp1_pre.trans hp1⟩
    -- Phase 2a: transfer `Sum.inl (Sum.inl hf.tm.k₁)` -> `Sum.inl (Sum.inr ())`.
    let k_f1 : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K := Sum.inl (Sum.inl hf.tm.k₁)
    let k_buf : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K := Sum.inl (Sum.inr ())
    let k_g0 : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K := Sum.inr hg.tm.k₀
    let S_p1 := sumStk (sumStk (haltList hf.tm mid1).stk emptyBuf) emptyG
    have hp2a := revTransfer_evals prog k_f1 k_buf (by simp [k_f1, k_buf])
      hf.outputAlphabet.toFun (default : βΓ) (fun v => v.1.2) (fun v o => ((v.1.1, o), v.2))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl) lbl2a lbl2b rfl
      mid1 ((hf.tm.initialState, none), hg.tm.initialState) S_p1 rfl
      (by simp [S_p1, k_f1])
    have hmid1_map : mid1.map hf.outputAlphabet.toFun = midB := by
      simp [mid1, List.map_map, Function.comp_def]
    have hbuf0 : S_p1 k_buf = [] := rfl
    rw [hbuf0, List.append_nil, hmid1_map, show mid1.length = midB.length by simp [mid1]] at hp2a
    let hp2a' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some lbl2a
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := S_p1 }
        (some { l := some lbl2b
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := Function.update (Function.update S_p1 k_f1 []) k_buf midB.reverse }) :=
      ⟨midB.length + 1, hp2a⟩
    -- Phase 2b: transfer `k_buf` -> `k_g0`.
    let S_p2a := Function.update (Function.update S_p1 k_f1 []) k_buf midB.reverse
    have hp2b := revTransfer_evals prog k_buf k_g0 (by simp [k_buf, k_g0])
      hg.inputAlphabet.invFun (hg.inputAlphabet.invFun (default : βΓ))
      (fun v => v.1.2.map hg.inputAlphabet.invFun)
      (fun v o => ((v.1.1, o.map hg.inputAlphabet.toFun), v.2))
      (fun _ o => by cases o <;> simp)
      (fun _ _ _ => rfl)
      (fun ⟨⟨_, o⟩, _⟩ => by cases o <;> simp)
      lbl2b (Sum.inr (Sum.inr (Sum.inl hg.tm.main))) rfl
      midB.reverse ((hf.tm.initialState, none), hg.tm.initialState) S_p2a rfl
      (Function.update_self ..)
    have hg0_empty : S_p2a k_g0 = [] := by
      dsimp [S_p2a, S_p1, k_g0, k_buf, k_f1, emptyG]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
    have hrev_map : (midB.reverse.map hg.inputAlphabet.invFun).reverse = mid2 := by
      rw [← List.map_reverse, List.reverse_reverse]
    rw [hg0_empty, List.append_nil, List.length_reverse, hrev_map] at hp2b
    let emptyL : ∀ k : hf.tm.K ⊕ Unit, List (sumΓ hf.tm.Γ (fun _ => βΓ) k) := fun _ => []
    have hstk_p2b : Function.update (Function.update S_p2a k_buf []) k_g0 mid2 =
        sumStk emptyL (initList hg.tm mid2).stk := by
      funext k
      rcases k with (k₁ | _) | k₂
      · by_cases hk1 : k₁ = hf.tm.k₁
        · subst hk1; dsimp [S_p2a, k_g0, k_buf, k_f1, emptyL]; simp [Function.update]
        · dsimp [S_p2a, S_p1, k_g0, k_buf, k_f1, emptyL]
          have h1 : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₀ := by simp
          have h2 : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inr ()) := by simp
          have h3 : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inl hf.tm.k₁) := by simp [hk1]
          simp [Function.update, h1, h2, h3, haltList_stk_ne hf.tm mid1 hk1]
      · dsimp [S_p2a, k_g0, k_buf, emptyL]; simp [Function.update]
      · by_cases hk2 : k₂ = hg.tm.k₀
        · subst hk2; simp [k_g0, Function.update]
        · dsimp [S_p2a, S_p1, k_g0, k_buf, k_f1, emptyG]
          have h1 : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₀ := by simp [hk2]
          have h2 : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inr ()) := by simp
          have h3 : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inl hf.tm.k₁) := by simp
          simp [Function.update, h1, h2, h3, initList_stk_ne hg.tm mid2 hk2]
    rw [hstk_p2b] at hp2b
    let hp2b' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some lbl2b
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := S_p2a }
        (some { l := some (Sum.inr (Sum.inr (Sum.inl hg.tm.main)))
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := sumStk emptyL (initList hg.tm mid2).stk }) :=
      ⟨midB.length + 1, hp2b⟩
    -- Phase 3: simulate `hg.tm` via `evalsTo_embedStmtR`, plus 1 final halt step!
    have hp3 := evalsTo_embedStmtR hg.tm prog (fun l => Sum.inr (Sum.inr (Sum.inl l))) lblDone
      (fun _ => rfl) out2.steps (initList hg.tm mid2) (haltList hg.tm outG)
      (hf.tm.initialState, none) emptyL rfl out2.evals_in_steps
    have hhalt_stk : sumStk emptyL (haltList hg.tm outG).stk =
        (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG).stk := by
      funext k
      rcases k with (k₁ | _) | k₂
      · have hne : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₁ := by simp
        exact (haltList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG hne).symm
      · have hne : (Sum.inl (Sum.inr ()) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₁ := by simp
        exact (haltList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG hne).symm
      · by_cases hk : k₂ = hg.tm.k₁
        · subst hk
          have h1 := haltList_stk_eq
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk]
        · have hne : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₁ := by simp [hk]
          have h1 := haltList_stk_ne
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG hne
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk, haltList_stk_ne hg.tm outG hk]
    rw [hhalt_stk] at hp3
    let hp3' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some (Sum.inr (Sum.inr (Sum.inl hg.tm.main)))
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := sumStk emptyL (initList hg.tm mid2).stk }
        (some { l := some lblDone
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG).stk }) :=
      ⟨out2.steps, hp3⟩
    let hp4' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some lblDone
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG).stk }
        (some (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG)) :=
      ⟨1, rfl⟩
    let evAll := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq hp1' hp2a') hp2b') hp3') hp4'
    have hmid_le : midB.length ≤ (outLenPoly hf).eval (ea a).length :=
      tm2ComputableInPolyTime_output_length_le hf a
    have hs1 : out1.steps ≤ hf.time.eval (ea a).length := out1.steps_le_m
    have hs2 : out2.steps ≤ hg.time.eval midB.length := out2.steps_le_m
    have hs2' : out2.steps ≤ (hg.time.comp (outLenPoly hf)).eval (ea a).length := by
      rw [Polynomial.eval_comp]
      exact le_trans hs2 (poly_eval_mono hg.time hmid_le)
    refine ⟨evAll, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [evAll, evalsTo_seq, EvalsTo.trans, hp1', hp2a', hp2b', hp3', hp4']
    omega

/-! ## 4. Generic Symbol-Mapping `FinTM2` and Balanced-Tree Working Alphabet `TreeSym` -/

instance : Inhabited CircuitSym := ⟨.sep⟩

inductive MapStk : Type
  | s0 | s1 | s2
  deriving DecidableEq

instance : Fintype MapStk where
  elems := {.s0, .s1, .s2}
  complete x := by cases x <;> simp

abbrev mapStkΓ (αΓ βΓ : Type) : MapStk → Type
  | .s0 => αΓ
  | .s1 => βΓ
  | .s2 => βΓ

def mapListProg {αΓ βΓ : Type} [Inhabited βΓ] (g : αΓ → βΓ) :
    MapStk → Turing.TM2.Stmt (mapStkΓ αΓ βΓ) MapStk (Option βΓ)
  | .s0 => revTransferStmt (Γ := mapStkΓ αΓ βΓ) .s0 .s1 g (default : βΓ) id (fun _ o => o) .s0 .s1
  | .s1 => revTransferStmt (Γ := mapStkΓ αΓ βΓ) .s1 .s2 id (default : βΓ) id (fun _ o => o) .s1 .s2
  | .s2 => .halt

abbrev mapListFinTM2 {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited βΓ]
    (g : αΓ → βΓ) : FinTM2 where
  K := MapStk
  k₀ := .s0
  k₁ := .s2
  Γ := mapStkΓ αΓ βΓ
  Λ := MapStk
  main := .s0
  σ := Option βΓ
  initialState := none
  Γk₀Fin := ‹Fintype αΓ›
  m := mapListProg g

/-- Linear-time `FinTM2` (with finite stack alphabets on all stacks) computing `List.map g`
for any symbol map `g : αΓ → βΓ` between finite alphabets. -/
noncomputable def mapListComputableInPolyTime
    {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    (g : αΓ → βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) where
  tm := mapListFinTM2 g
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun xs := by
    let prog := mapListProg g
    let in0 : List αΓ := List.map (Equiv.refl αΓ).invFun xs
    let out0 : List βΓ := List.map (Equiv.refl βΓ).invFun (xs.map g)
    have hin0 : in0 = xs := List.map_id xs
    have hout0 : out0 = xs.map g := List.map_id (xs.map g)
    have h0_stk : (initList (mapListFinTM2 g) in0).stk .s0 = xs := by
      have h1 := initList_stk_eq (mapListFinTM2 g) in0
      dsimp only [mapListFinTM2] at h1
      exact h1.trans hin0
    have hp1 := revTransfer_evals prog .s0 .s1 (by decide) g (default : βΓ) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .s0 .s1 rfl
      xs none (initList (mapListFinTM2 g) in0).stk rfl h0_stk
    have h1_empty : (initList (mapListFinTM2 g) in0).stk .s1 = [] := rfl
    rw [h1_empty, List.append_nil] at hp1
    let S1 := Function.update (Function.update (initList (mapListFinTM2 g) in0).stk .s0 []) .s1
      (xs.map g).reverse
    have hp2 := revTransfer_evals prog .s1 .s2 (by decide) id (default : βΓ) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .s1 .s2 rfl
      (xs.map g).reverse none S1 rfl (Function.update_self ..)
    have h2_empty : S1 .s2 = [] := rfl
    rw [h2_empty, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse,
      List.length_map] at hp2
    have hstk_end : Function.update (Function.update S1 .s1 []) .s2 (xs.map g) =
        (haltList (mapListFinTM2 g) out0).stk := by
      funext k
      cases k <;> simp [S1, mapListFinTM2, haltList, Function.update, hout0]
    rw [hstk_end] at hp2
    let ev1 : EvalsTo (mapListFinTM2 g).step (initList (mapListFinTM2 g) in0)
        (some ⟨some .s1, none, S1⟩) := ⟨xs.length + 1, hp1⟩
    let ev2 : EvalsTo (mapListFinTM2 g).step ⟨some .s1, none, S1⟩
        (some ⟨some .s2, none, (haltList (mapListFinTM2 g) out0).stk⟩) := ⟨xs.length + 1, hp2⟩
    let ev3 : EvalsTo (mapListFinTM2 g).step
        ⟨some .s2, none, (haltList (mapListFinTM2 g) out0).stk⟩
        (some (haltList (mapListFinTM2 g) out0)) := ⟨1, rfl⟩
    refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      id_eq]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
    omega

/-- Finite balanced-tree working alphabet (`14` symbols) supporting arbitrary nested pairs of unary
numbers, booleans, bitstrings, and flat `CircuitSym` lists without escaping `Fintype`. -/
inductive TreeSym : Type
  | lbr
  | rbr
  | sym (s : CircuitSym)
  deriving DecidableEq, Repr

instance : Inhabited TreeSym := ⟨.sym .sep⟩

instance : Fintype TreeSym :=
  Fintype.ofEquiv (Bool ⊕ CircuitSym)
    { toFun := fun
        | Sum.inl false => .lbr
        | Sum.inl true => .rbr
        | Sum.inr s => .sym s
      invFun := fun
        | .lbr => Sum.inl false
        | .rbr => Sum.inl true
        | .sym s => Sum.inr s
      left_inv := fun
        | Sum.inl false => rfl
        | Sum.inl true => rfl
        | Sum.inr _ => rfl
      right_inv := fun
        | .lbr => rfl
        | .rbr => rfl
        | .sym _ => rfl }

/-- Well-parenthesized `TreeSym` words (`lbr` and `rbr` balanced). -/
inductive Balanced : List TreeSym → Prop
  | nil : Balanced []
  | sym (s : CircuitSym) {xs : List TreeSym} : Balanced xs → Balanced (.sym s :: xs)
  | pair {u v : List TreeSym} : Balanced u → Balanced v → Balanced ((.lbr :: u ++ [.rbr]) ++ v)

lemma balanced_append {u v : List TreeSym} (hu : Balanced u) (hv : Balanced v) :
    Balanced (u ++ v) := by
  induction hu with
  | nil => simpa using hv
  | sym s _ ih => simpa using Balanced.sym s ih
  | pair hu₁ _ _ ih₂ =>
      rw [List.append_assoc]
      exact Balanced.pair hu₁ ih₂

lemma balanced_map_sym (l : List CircuitSym) : Balanced (l.map TreeSym.sym) := by
  induction l with
  | nil => exact Balanced.nil
  | cons s rest ih => exact Balanced.sym s ih

lemma balanced_replicate_sym (n : ℕ) (s : CircuitSym) :
    Balanced (List.replicate n (TreeSym.sym s)) := by
  have h : List.replicate n (TreeSym.sym s) = (List.replicate n s).map TreeSym.sym := by
    simp [List.map_replicate]
  rw [h]
  exact balanced_map_sym _

/-- Bundled balanced encoding of a type `α` into `List TreeSym`. -/
structure TreeEnc (α : Type) where
  encode : α → List TreeSym
  balanced : ∀ a : α, Balanced (encode a)

def unitEnc : TreeEnc Unit where
  encode _ := []
  balanced _ := Balanced.nil

def boolEnc : TreeEnc Bool where
  encode b := if b then [.sym .tick] else []
  balanced b := by cases b <;> [exact Balanced.nil; exact Balanced.sym .tick Balanced.nil]

def natEnc : TreeEnc ℕ where
  encode n := List.replicate n (.sym .tick)
  balanced n := balanced_replicate_sym n .tick

def rawEnc : TreeEnc (List CircuitSym) where
  encode l := l.map .sym
  balanced := balanced_map_sym

def boolListEnc : TreeEnc (List Bool) where
  encode bs := bs.map fun b => if b then .sym .tick else .sym .sep
  balanced bs := by
    induction bs with
    | nil => exact Balanced.nil
    | cons b rest ih =>
        cases b <;> [exact Balanced.sym .sep ih; exact Balanced.sym .tick ih]

def pairEnc {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) : TreeEnc (α × β) where
  encode p := (.lbr :: ea.encode p.1 ++ [.rbr]) ++ eb.encode p.2
  balanced p := Balanced.pair (ea.balanced p.1) (eb.balanced p.2)

/-- Polynomial-time `TM2` computability between two `TreeEnc`-encoded types. -/
abbrev PolyComp {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) (f : α → β) : Type 1 :=
  TM2ComputableInPolyTime ea.encode eb.encode f

/-- Transport a `TM2ComputableInPolyTime` certificate along matching serialized inputs/outputs. -/
noncomputable def tm2Reencode
    {α₁ α₂ β₁ β₂ αΓ βΓ : Type}
    {ea₁ : α₁ → List αΓ} {ea₂ : α₂ → List αΓ}
    {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hf : TM2ComputableInPolyTime ea₁ eb₁ f₁)
    (castIn : α₂ → α₁)
    (h_in : ∀ a₂, ea₁ (castIn a₂) = ea₂ a₂)
    (h_out : ∀ a₂, eb₁ (f₁ (castIn a₂)) = eb₂ (f₂ a₂)) :
    TM2ComputableInPolyTime ea₂ eb₂ f₂ where
  tm := hf.tm
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hf.outputAlphabet
  time := hf.time
  outputsFun a₂ := by
    simpa only [h_in a₂, h_out a₂] using hf.outputsFun (castIn a₂)

noncomputable def PolyComp.congr {α β : Type} {ea : TreeEnc α} {eb : TreeEnc β}
    {f g : α → β} (hfg : ∀ a, f a = g a) (hf : PolyComp ea eb f) : PolyComp ea eb g :=
  tm2Reencode hf id (fun _ => rfl) (fun a => congrArg eb.encode (hfg a))

noncomputable def boolListToTree :
    TM2ComputableInPolyTime (id : List Bool → List Bool) boolListEnc.encode id :=
  tm2Reencode
    (mapListComputableInPolyTime fun b : Bool =>
      if b then TreeSym.sym .tick else TreeSym.sym .sep)
    id (fun _ => rfl) (fun _ => rfl)

noncomputable def treeToBoolList :
    TM2ComputableInPolyTime boolListEnc.encode (id : List Bool → List Bool) id :=
  tm2Reencode
    (mapListComputableInPolyTime fun t : TreeSym => decide (t = .sym .tick))
    boolListEnc.encode (fun _ => rfl)
    (fun bs => by
      dsimp [boolListEnc]
      rw [List.map_map]
      have h : ((fun t : TreeSym => decide (t = .sym .tick)) ∘
          fun b : Bool => if b then TreeSym.sym .tick else TreeSym.sym .sep) = id := by
        funext b; cases b <;> rfl
      rw [h, List.map_id])

noncomputable def circuitSymToRaw :
    TM2ComputableInPolyTime (id : List CircuitSym → List CircuitSym) rawEnc.encode id :=
  tm2Reencode (mapListComputableInPolyTime TreeSym.sym) id (fun _ => rfl) (fun _ => rfl)

noncomputable def rawToCircuitSym :
    TM2ComputableInPolyTime rawEnc.encode (id : List CircuitSym → List CircuitSym) id :=
  let unSym : TreeSym → CircuitSym
    | .sym s => s
    | _ => .sep
  tm2Reencode (mapListComputableInPolyTime unSym) rawEnc.encode (fun _ => rfl)
    (fun cs => by
      dsimp [rawEnc]
      rw [List.map_map]
      have h : (unSym ∘ TreeSym.sym) = id := by funext s; rfl
      rw [h, List.map_id])

noncomputable def rawLenPrim : PolyComp rawEnc natEnc List.length :=
  tm2Reencode (mapListComputableInPolyTime fun _ : TreeSym => TreeSym.sym .tick)
    rawEnc.encode (fun _ => rfl)
    (fun cs => by
      dsimp [rawEnc, natEnc]
      rw [List.map_map, Function.comp_def, List.map_const'])

noncomputable def boolListLenPrim : PolyComp boolListEnc natEnc List.length :=
  tm2Reencode (mapListComputableInPolyTime fun _ : TreeSym => TreeSym.sym .tick)
    boolListEnc.encode (fun _ => rfl)
    (fun bs => by
      dsimp [boolListEnc, natEnc]
      rw [List.map_map, Function.comp_def, List.map_const'])

/-! ## 5. Pair-Splitting, Structural `PolyComp` Combinators, and Bounded Iteration -/

lemma iterate_step_trans {α : Type*} (f : α → Option α) {m n : ℕ} {a b c : α}
    (h₁ : (flip bind f)^[m] (some a) = some b)
    (h₂ : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm m n, Function.iterate_add_apply, h₁, h₂]

lemma iterate_embedStmtL {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ σ₁ σ₂ : Type}
    (localM : Λ₁ → Turing.TM2.Stmt Γ₁ Λ₁ σ₁)
    (M : Λ → Turing.TM2.Stmt (sumΓ Γ₁ Γ₂) Λ (σ₁ × σ₂))
    (injΛ : Λ₁ → Λ) (doneΛ : Λ)
    (hM : ∀ l : Λ₁, M (injΛ l) = embedStmtL injΛ doneΛ (localM l)) :
    ∀ (n : ℕ) (l l' : Λ₁) (v₁ v₁' : σ₁) (S₁ S₁' : ∀ k, List (Γ₁ k))
      (v₂ : σ₂) (S₂ : ∀ k, List (Γ₂ k)),
      (flip bind (Turing.TM2.step localM))^[n] (some ⟨some l, v₁, S₁⟩) =
        some ⟨some l', v₁', S₁'⟩ →
      (flip bind (Turing.TM2.step M))^[n] (some ⟨some (injΛ l), (v₁, v₂), sumStk S₁ S₂⟩) =
        some ⟨some (injΛ l'), (v₁', v₂), sumStk S₁' S₂⟩
  | 0, l, l', v₁, v₁', S₁, S₁', v₂, S₂, h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq, Turing.TM2.Cfg.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
  | n + 1, l, l', v₁, v₁', S₁, S₁', v₂, S₂, h => by
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hstep : Turing.TM2.step localM ⟨some l, v₁, S₁⟩ =
          some (Turing.TM2.stepAux (localM l) v₁ S₁) := rfl
      rw [hstep] at h
      rcases hnext : Turing.TM2.stepAux (localM l) v₁ S₁ with ⟨ol₁, vn₁, Sn₁⟩
      rw [hnext] at h
      cases ol₁ with
      | none =>
          cases n with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq,
                Turing.TM2.Cfg.mk.injEq, reduceCtorEq] at h
              exact False.elim h.1
          | succ k =>
              rw [Function.iterate_succ_apply, flip_bind_some] at h
              have hnone : Turing.TM2.step localM ⟨none, vn₁, Sn₁⟩ = none := rfl
              rw [hnone, iterate_flip_bind_none] at h
              cases h
      | some l₁ =>
          rw [Function.iterate_succ_apply, flip_bind_some]
          dsimp only [Turing.TM2.step]
          rw [hM l, stepAux_embedStmtL injΛ doneΛ (localM l) v₁ v₂ S₁ S₂, hnext]
          exact iterate_embedStmtL localM M injΛ doneΛ hM n l₁ l' vn₁ v₁' Sn₁ S₁' v₂ S₂ h

inductive Stk5 : Type
  | s0 | s1 | s2 | s3 | s4
  deriving DecidableEq

instance : Fintype Stk5 where
  elems := {.s0, .s1, .s2, .s3, .s4}
  complete x := by cases x <;> simp

inductive Lbl8 : Type
  | l0 | l1 | l2 | l3 | l4 | l5 | l6 | l7
  deriving DecidableEq

instance : Fintype Lbl8 where
  elems := {.l0, .l1, .l2, .l3, .l4, .l5, .l6, .l7}
  complete x := by cases x <;> simp

abbrev treeStk5Γ : Stk5 → Type := fun _ => TreeSym

/-- Linear-time loop emptying stack `k_src` using an `Option TreeSym` scratch slot. -/
def clearStkStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_src : K)
    (getOpt : σ → Option TreeSym) (setOpt : σ → Option TreeSym → σ)
    (lbl nextLbl : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_src (fun v x => setOpt v (x.map fun _ => TreeSym.lbr))
    (.branch (fun v => (getOpt v).isSome)
      (.load (fun v => setOpt v none) (.goto fun _ => lbl))
      (.load (fun v => setOpt v none) (.goto fun _ => nextLbl)))

lemma clearStk_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (k_src : K)
    (getOpt : σ → Option TreeSym) (setOpt : σ → Option TreeSym → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lbl nextLbl : Λ)
    (hM : M lbl = clearStkStmt k_src getOpt setOpt lbl nextLbl) :
    ∀ (xs : List (Γ k_src)) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
        some ⟨some nextLbl, v, Function.update S k_src []⟩
  | [], v, S, hv0, hS => by
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
        Turing.TM2.step, hM, clearStkStmt, Turing.TM2.stepAux, hS, List.head?_nil,
        Option.map_none, List.tail_nil, hget_set, Option.isSome_none, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
  | _ :: rest, v, S, hv0, hS => by
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      simp only [Turing.TM2.step, hM, clearStkStmt, Turing.TM2.stepAux, hS, List.head?_cons,
        Option.map_some, List.tail_cons, hget_set, Option.isSome_some, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
      let S' := Function.update S k_src rest
      change (flip bind (Turing.TM2.step M))^[rest.length + 1] (some ⟨some lbl, v, S'⟩) = _
      rw [clearStk_evals M k_src getOpt setOpt hget_set hset_set hset_get lbl nextLbl hM
        rest v S' hv0 (Function.update_self ..)]
      simp [S', Function.update_idem]

/-- Single-step statement pushing a fixed list `cs` onto `k_dst` (in reverse order of `cs`). -/
def pushConstStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_dst : K) : List (Γ k_dst) → Λ → Turing.TM2.Stmt Γ Λ σ
  | [], nextLbl => .goto fun _ => nextLbl
  | c :: cs, nextLbl => .push k_dst (fun _ => c) (pushConstStmt k_dst cs nextLbl)

lemma stepAux_pushConstStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k_dst : K) (cs : List (Γ k_dst)) (nextLbl : Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (pushConstStmt k_dst cs nextLbl) v S =
      ⟨some nextLbl, v, Function.update S k_dst (cs.reverse ++ S k_dst)⟩ := by
  induction cs generalizing S with
  | nil =>
      simp only [pushConstStmt, Turing.TM2.stepAux, List.reverse_nil, List.nil_append]
      congr 1; funext k
      by_cases hk : k = k_dst
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
  | cons c rest ih =>
      simp only [pushConstStmt, Turing.TM2.stepAux]
      rw [ih (Function.update S k_dst (c :: S k_dst))]
      congr 1; funext k
      by_cases hk : k = k_dst
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]

/-- Generic 1-pass stack-pop-and-dual-push loop transferring `k_src` in reverse onto both
`k_dst₁` and `k_dst₂`. -/
def dupRevTransferStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_src k_dst₁ k_dst₂ : K)
    (map₁ : Γ k_src → Γ k_dst₁) (dflt₁ : Γ k_dst₁)
    (map₂ : Γ k_src → Γ k_dst₂) (dflt₂ : Γ k_dst₂)
    (getOpt : σ → Option (Γ k_src)) (setOpt : σ → Option (Γ k_src) → σ)
    (lbl nextLbl : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_src (fun v x => setOpt v x)
    (.branch (fun v => (getOpt v).isSome)
      (.push k_dst₁ (fun v => Option.elim (getOpt v) dflt₁ map₁)
        (.push k_dst₂ (fun v => Option.elim (getOpt v) dflt₂ map₂)
          (.load (fun v => setOpt v none) (.goto fun _ => lbl))))
      (.load (fun v => setOpt v none) (.goto fun _ => nextLbl)))

lemma dupRevTransfer_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ)
    (k_src k_dst₁ k_dst₂ : K)
    (hne₀₁ : k_src ≠ k_dst₁) (hne₀₂ : k_src ≠ k_dst₂) (hne₁₂ : k_dst₁ ≠ k_dst₂)
    (map₁ : Γ k_src → Γ k_dst₁) (dflt₁ : Γ k_dst₁)
    (map₂ : Γ k_src → Γ k_dst₂) (dflt₂ : Γ k_dst₂)
    (getOpt : σ → Option (Γ k_src)) (setOpt : σ → Option (Γ k_src) → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lbl nextLbl : Λ)
    (hM : M lbl = dupRevTransferStmt k_src k_dst₁ k_dst₂ map₁ dflt₁ map₂ dflt₂
      getOpt setOpt lbl nextLbl) :
    ∀ (xs : List (Γ k_src)) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
        some ⟨some nextLbl, v,
          Function.update
            (Function.update (Function.update S k_src []) k_dst₁
              ((xs.map map₁).reverse ++ S k_dst₁))
            k_dst₂ ((xs.map map₂).reverse ++ S k_dst₂)⟩
  | [], v, S, hv0, hS => by
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
        Turing.TM2.step, hM, dupRevTransferStmt, Turing.TM2.stepAux, hS, List.head?_nil,
        List.tail_nil, hget_set, Option.isSome_none, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
      congr 2; funext k
      by_cases hk2 : k = k_dst₂
      · subst hk2; simp [Function.update, hne₀₂.symm]
      · by_cases hk1 : k = k_dst₁
        · subst hk1; simp [Function.update, hk2, hne₀₁.symm]
        · by_cases hk0 : k = k_src
          · subst hk0; simp [Function.update, hk2, hk1]
          · simp [Function.update, hk2, hk1, hk0]
  | x :: rest, v, S, hv0, hS => by
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      simp only [Turing.TM2.step, hM, dupRevTransferStmt, Turing.TM2.stepAux, hS, List.head?_cons,
        List.tail_cons, hget_set, Option.isSome_some, cond, Option.elim_some, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      have hd1 : Function.update S k_src rest k_dst₁ = S k_dst₁ :=
        Function.update_of_ne hne₀₁.symm ..
      have hd2 : Function.update (Function.update S k_src rest) k_dst₁
          (map₁ x :: S k_dst₁) k_dst₂ = S k_dst₂ := by
        rw [Function.update_of_ne hne₁₂.symm, Function.update_of_ne hne₀₂.symm]
      rw [hv_eq, hd1, hd2]
      let S' := Function.update
        (Function.update (Function.update S k_src rest) k_dst₁ (map₁ x :: S k_dst₁))
        k_dst₂ (map₂ x :: S k_dst₂)
      have hS'_src : S' k_src = rest := by
        dsimp [S']
        rw [Function.update_of_ne hne₀₂, Function.update_of_ne hne₀₁, Function.update_self]
      change (flip bind (Turing.TM2.step M))^[rest.length + 1] (some ⟨some lbl, v, S'⟩) = _
      rw [dupRevTransfer_evals M k_src k_dst₁ k_dst₂ hne₀₁ hne₀₂ hne₁₂
        map₁ dflt₁ map₂ dflt₂ getOpt setOpt hget_set hset_set hset_get lbl nextLbl hM
        rest v S' hv0 hS'_src]
      congr 2; funext k
      by_cases hk2 : k = k_dst₂
      · subst hk2; simp [S', Function.update]
      · by_cases hk1 : k = k_dst₁
        · subst hk1; simp [S', Function.update, hk2]
        · by_cases hk0 : k = k_src
          · subst hk0; simp [Function.update, hk2, hk1]
          · simp [S', Function.update, hk2, hk1, hk0]

/-- Balanced-parenthesis scanner popping `u` from `k_src` onto `k_dst` (in reverse) until the
matching closing `.rbr` at depth `0` (`k_dep` empty), leaving the suffix after `.rbr` on `k_src`. -/
def scanBalancedStmt {K : Type} {Λ : Type}
    (k_src k_dst k_dep : K) (lbl nextLbl : Λ) :
    Turing.TM2.Stmt (fun _ : K => TreeSym) Λ (Option TreeSym) :=
  .pop k_src (fun _ x => x)
    (.branch (fun v => decide (v = some .lbr))
      (.push k_dst (fun _ => .lbr)
        (.push k_dep (fun _ => .lbr)
          (.load (fun _ => none) (.goto fun _ => lbl))))
      (.branch (fun v => decide (v = some .rbr))
        (.pop k_dep (fun _ d => d)
          (.branch (fun v => v.isSome)
            (.push k_dst (fun _ => .rbr)
              (.load (fun _ => none) (.goto fun _ => lbl)))
            (.load (fun _ => none) (.goto fun _ => nextLbl))))
        (.branch (fun v => v.isSome)
          (.push k_dst (fun v => v.getD (.sym .sep))
            (.load (fun _ => none) (.goto fun _ => lbl)))
          (.load (fun _ => none) (.goto fun _ => nextLbl)))))

lemma scanBalanced_inner {K : Type} [DecidableEq K] {Λ : Type}
    (M : Λ → Turing.TM2.Stmt (fun _ : K => TreeSym) Λ (Option TreeSym))
    (k_src k_dst k_dep : K)
    (hne_sd : k_src ≠ k_dst) (hne_sp : k_src ≠ k_dep) (hne_dp : k_dst ≠ k_dep)
    (lbl nextLbl : Λ)
    (hM : M lbl = scanBalancedStmt k_src k_dst k_dep lbl nextLbl) :
    ∀ {u : List TreeSym} (_ : Balanced u) (rest : List TreeSym) (d : ℕ)
      (S : K → List TreeSym),
      S k_src = u ++ rest →
      S k_dep = List.replicate d .lbr →
      (flip bind (Turing.TM2.step M))^[u.length] (some ⟨some lbl, none, S⟩) =
        some ⟨some lbl, none,
          Function.update (Function.update S k_src rest) k_dst (u.reverse ++ S k_dst)⟩ := by
  intro u hu
  induction hu with
  | nil =>
      intro rest d S hsrc _
      simp only [List.length_nil, Function.iterate_zero_apply, Option.some.injEq,
        Turing.TM2.Cfg.mk.injEq, true_and]
      simp only [List.nil_append, List.reverse_nil] at hsrc ⊢
      funext k
      by_cases hkd : k = k_dst
      · subst hkd; simp [Function.update]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd, hsrc]
        · simp [Function.update, hkd, hks]
  | @sym s xs _ ih =>
      intro rest d S hsrc hdep
      rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some]
      simp only [List.cons_append] at hsrc
      simp only [Turing.TM2.step, hM, scanBalancedStmt, Turing.TM2.stepAux, hsrc, List.head?_cons,
        List.tail_cons, Option.some.injEq, reduceCtorEq, decide_false, cond, Option.isSome_some,
        Option.getD_some]
      have hdst0 : Function.update S k_src (xs ++ rest) k_dst = S k_dst :=
        Function.update_of_ne hne_sd.symm ..
      rw [hdst0]
      let S₁ := Function.update (Function.update S k_src (xs ++ rest)) k_dst (.sym s :: S k_dst)
      have hS₁_src : S₁ k_src = xs ++ rest := by
        dsimp [S₁]; rw [Function.update_of_ne hne_sd, Function.update_self]
      have hS₁_dep : S₁ k_dep = List.replicate d .lbr := by
        dsimp [S₁]; rw [Function.update_of_ne hne_dp.symm, Function.update_of_ne hne_sp.symm, hdep]
      rw [ih rest d S₁ hS₁_src hS₁_dep]
      congr 2; funext k
      by_cases hkd : k = k_dst
      · subst hkd; simp [S₁, Function.update, List.reverse_cons, List.append_assoc]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · simp [S₁, Function.update, hkd, hks]
  | @pair u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
      intro rest d S hsrc hdep
      have hsrc' : S k_src = .lbr :: (u₁ ++ (.rbr :: (u₂ ++ rest))) := by
        simpa [List.append_assoc] using hsrc
      -- Step 1: pop `.lbr`, push `.lbr` onto `k_dst` and `k_dep`.
      have hstep1 : (flip bind (Turing.TM2.step M))^[1] (some ⟨some lbl, none, S⟩) =
          some ⟨some lbl, none,
            Function.update
              (Function.update
                (Function.update S k_src (u₁ ++ (.rbr :: (u₂ ++ rest))))
                k_dst (.lbr :: S k_dst))
              k_dep (List.replicate (d + 1) .lbr)⟩ := by
        simp only [Function.iterate_one, flip_bind_some, Turing.TM2.step, hM, scanBalancedStmt,
          Turing.TM2.stepAux, hsrc', List.head?_cons, List.tail_cons, decide_true, cond]
        have hd0 : Function.update S k_src (u₁ ++ (.rbr :: (u₂ ++ rest))) k_dst = S k_dst :=
          Function.update_of_ne hne_sd.symm ..
        have hp0 : Function.update
            (Function.update S k_src (u₁ ++ (.rbr :: (u₂ ++ rest)))) k_dst (.lbr :: S k_dst)
            k_dep = List.replicate d .lbr := by
          rw [Function.update_of_ne hne_dp.symm, Function.update_of_ne hne_sp.symm, hdep]
        rw [hd0, hp0, List.replicate_succ]
      let S₁ := Function.update
        (Function.update
          (Function.update S k_src (u₁ ++ (.rbr :: (u₂ ++ rest))))
          k_dst (.lbr :: S k_dst))
        k_dep (List.replicate (d + 1) .lbr)
      -- Step 2: `u₁.length` steps on `u₁` at depth `d + 1`.
      have hS₁_src : S₁ k_src = u₁ ++ (.rbr :: (u₂ ++ rest)) := by
        dsimp [S₁]
        rw [Function.update_of_ne hne_sp, Function.update_of_ne hne_sd, Function.update_self]
      have hS₁_dep : S₁ k_dep = List.replicate (d + 1) .lbr := Function.update_self ..
      have hstep2 := ih₁ (.rbr :: (u₂ ++ rest)) (d + 1) S₁ hS₁_src hS₁_dep
      let S₂ := Function.update (Function.update S₁ k_src (.rbr :: (u₂ ++ rest))) k_dst
        (u₁.reverse ++ S₁ k_dst)
      -- Step 3: pop `.rbr` and pop `k_dep` (`d + 1 -> d`), push `.rbr` onto `k_dst`.
      have hS₂_src : S₂ k_src = .rbr :: (u₂ ++ rest) := by
        dsimp [S₂]; rw [Function.update_of_ne hne_sd, Function.update_self]
      have hS₂_dep : S₂ k_dep = .lbr :: List.replicate d .lbr := by
        dsimp [S₂]
        rw [Function.update_of_ne hne_dp.symm, Function.update_of_ne hne_sp.symm, hS₁_dep,
          List.replicate_succ]
      have hstep3 : (flip bind (Turing.TM2.step M))^[1] (some ⟨some lbl, none, S₂⟩) =
          some ⟨some lbl, none,
            Function.update
              (Function.update
                (Function.update S₂ k_src (u₂ ++ rest))
                k_dep (List.replicate d .lbr))
              k_dst (.rbr :: S₂ k_dst)⟩ := by
        simp only [Function.iterate_one, flip_bind_some, Turing.TM2.step, hM, scanBalancedStmt,
          Turing.TM2.stepAux, hS₂_src, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, decide_false, decide_true, cond]
        have hp2 : Function.update S₂ k_src (u₂ ++ rest) k_dep =
            .lbr :: List.replicate d .lbr := by
          rw [Function.update_of_ne hne_sp.symm, hS₂_dep]
        rw [hp2]
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some]
        have hd2 : Function.update
            (Function.update S₂ k_src (u₂ ++ rest)) k_dep (List.replicate d .lbr) k_dst =
            S₂ k_dst := by
          rw [Function.update_of_ne hne_dp, Function.update_of_ne hne_sd.symm]
        rw [hd2]
      let S₃ := Function.update
        (Function.update
          (Function.update S₂ k_src (u₂ ++ rest))
          k_dep (List.replicate d .lbr))
        k_dst (.rbr :: S₂ k_dst)
      -- Step 4: `u₂.length` steps on `u₂` at depth `d`.
      have hS₃_src : S₃ k_src = u₂ ++ rest := by
        dsimp [S₃]
        rw [Function.update_of_ne hne_sd, Function.update_of_ne hne_sp, Function.update_self]
      have hS₃_dep : S₃ k_dep = List.replicate d .lbr := by
        dsimp [S₃]; rw [Function.update_of_ne hne_dp.symm, Function.update_self]
      have hstep4 := ih₂ rest d S₃ hS₃_src hS₃_dep
      have htot := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ hstep1 hstep2) hstep3) hstep4
      have hlen : 1 + u₁.length + 1 + u₂.length = ((TreeSym.lbr :: u₁ ++ [TreeSym.rbr]) ++ u₂).length := by
        simp; omega
      rw [hlen] at htot
      refine htot.trans ?_
      congr 2; funext k
      by_cases hkd : k = k_dst
      · subst hkd
        have hS₁_dst : S₁ k = .lbr :: S k := by
          dsimp [S₁]; rw [Function.update_of_ne hne_dp, Function.update_self]
        have hS₂_dst : S₂ k = u₁.reverse ++ (.lbr :: S k) := by
          dsimp [S₂]; rw [Function.update_self, hS₁_dst]
        have hS₃_dst : S₃ k = .rbr :: (u₁.reverse ++ (.lbr :: S k)) := by
          dsimp [S₃]; rw [Function.update_self, hS₂_dst]
        simp [Function.update, hS₃_dst, List.append_assoc]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · by_cases hkp : k = k_dep
          · subst hkp
            simp [S₃, Function.update, hkd, hks, hdep]
          · simp [S₃, S₂, S₁, Function.update, hkd, hks, hkp]

/-- Full `pairEnc` splitting lemma: starting at `lblOpen` (which pops the leading `.lbr` and jumps
to `lblScan`), in `u.length + 2` steps `(.lbr :: u ++ [.rbr]) ++ v` on `k_src` splits into
`k_dst := u.reverse ++ S k_dst` and `k_src := v`, with `k_dep` remaining `[]`. -/
lemma splitPair_evals {K : Type} [DecidableEq K] {Λ : Type}
    (M : Λ → Turing.TM2.Stmt (fun _ : K => TreeSym) Λ (Option TreeSym))
    (k_src k_dst k_dep : K)
    (hne_sd : k_src ≠ k_dst) (hne_sp : k_src ≠ k_dep) (hne_dp : k_dst ≠ k_dep)
    (lblOpen lblScan nextLbl : Λ)
    (hOpen : M lblOpen = .pop k_src (fun _ _ => none) (.goto fun _ => lblScan))
    (hScan : M lblScan = scanBalancedStmt k_src k_dst k_dep lblScan nextLbl)
    {u : List TreeSym} (hu : Balanced u) (v : List TreeSym)
    (S : K → List TreeSym)
    (hsrc : S k_src = (.lbr :: u ++ [.rbr]) ++ v)
    (hdep : S k_dep = []) :
    (flip bind (Turing.TM2.step M))^[u.length + 2] (some ⟨some lblOpen, none, S⟩) =
      some ⟨some nextLbl, none,
        Function.update (Function.update S k_src v) k_dst (u.reverse ++ S k_dst)⟩ := by
  have hsrc' : S k_src = .lbr :: (u ++ (.rbr :: v)) := by
    simpa [List.append_assoc] using hsrc
  have h1 : (flip bind (Turing.TM2.step M))^[1] (some ⟨some lblOpen, none, S⟩) =
      some ⟨some lblScan, none, Function.update S k_src (u ++ (.rbr :: v))⟩ := by
    change Turing.TM2.step M ⟨some lblOpen, none, S⟩ = _
    simp [Turing.TM2.step, hOpen, Turing.TM2.stepAux, hsrc']
  let S₁ := Function.update S k_src (u ++ (.rbr :: v))
  have hS₁_dep : S₁ k_dep = List.replicate 0 .lbr := by
    dsimp [S₁]; rw [Function.update_of_ne hne_sp.symm, hdep]
  have h2 := scanBalanced_inner M k_src k_dst k_dep hne_sd hne_sp hne_dp lblScan nextLbl hScan
    hu (.rbr :: v) 0 S₁ (Function.update_self ..) hS₁_dep
  let S₂ := Function.update (Function.update S₁ k_src (.rbr :: v)) k_dst (u.reverse ++ S₁ k_dst)
  have hS₂_src : S₂ k_src = .rbr :: v := by
    dsimp [S₂]; rw [Function.update_of_ne hne_sd, Function.update_self]
  have hS₂_dep : S₂ k_dep = [] := by
    dsimp [S₂, S₁]
    rw [Function.update_of_ne hne_dp.symm, Function.update_of_ne hne_sp.symm,
      Function.update_of_ne hne_sp.symm, hdep]
  have hp : Function.update S₂ k_src v k_dep = [] := by
    rw [Function.update_of_ne hne_sp.symm, hS₂_dep]
  have h3 : (flip bind (Turing.TM2.step M))^[1] (some ⟨some lblScan, none, S₂⟩) =
      some ⟨some nextLbl, none, Function.update S₂ k_src v⟩ := by
    change Turing.TM2.step M ⟨some lblScan, none, S₂⟩ = _
    simp only [Turing.TM2.step, hScan, scanBalancedStmt, Turing.TM2.stepAux, hS₂_src,
      List.head?_cons, List.tail_cons, Option.some.injEq, reduceCtorEq, decide_false, decide_true,
      cond, hp, List.head?_nil, List.tail_nil, Option.isSome_none]
    congr 1
    funext k
    by_cases hkp : k = k_dep
    · subst hkp; rw [Function.update_self]; exact hp.symm
    · rw [Function.update_of_ne hkp]
  have htot := iterate_step_trans _ (iterate_step_trans _ h1 h2) h3
  rw [show 1 + u.length + 1 = u.length + 2 by omega] at htot
  refine htot.trans ?_
  congr 2; funext k
  by_cases hkd : k = k_dst
  · subst hkd
    have hS₁_dst : S₁ k = S k := Function.update_of_ne hne_sd.symm ..
    simp [S₂, Function.update, hne_sd.symm, hS₁_dst]
  · by_cases hks : k = k_src
    · subst hks; simp [Function.update, hkd]
    · simp [S₂, S₁, Function.update, hkd, hks]

/-! ### Core `PolyComp` Structural Combinators (`idComp`, `seq`, `const`, `fst`, `snd`, `dup`, `swap`) -/

noncomputable def PolyComp.idComp {α : Type} (ea : TreeEnc α) : PolyComp ea ea _root_.id :=
  tm2Reencode (mapListComputableInPolyTime (_root_.id : TreeSym → TreeSym))
    ea.encode (fun _ => rfl) (fun a => List.map_id (ea.encode a))

noncomputable def PolyComp.seq {α β γ : Type} {ea : TreeEnc α} {eb : TreeEnc β}
    {ec : TreeEnc γ} {f : α → β} {g : β → γ}
    (hf : PolyComp ea eb f) (hg : PolyComp eb ec g) :
    PolyComp ea ec (fun a => g (f a)) :=
  compComputableInPolyTime hf hg

def constTreeProg (cs : List TreeSym) :
    Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => clearStkStmt .s0 id (fun _ o => o) .l0 .l1
  | .l1 => pushConstStmt .s4 cs.reverse .l2
  | _ => .halt

abbrev constTreeFinTM2 (cs : List TreeSym) : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := constTreeProg cs

noncomputable def PolyComp.const {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) (b : β) :
    PolyComp ea eb (fun _ => b) where
  tm := constTreeFinTM2 (eb.encode b)
  inputAlphabet := Equiv.refl TreeSym
  outputAlphabet := Equiv.refl TreeSym
  time := Polynomial.X + Polynomial.C 3
  outputsFun a := by
    let cs := eb.encode b
    let tm := constTreeFinTM2 cs
    let in0 := List.map (Equiv.refl TreeSym).invFun (ea.encode a)
    let out0 := List.map (Equiv.refl TreeSym).invFun cs
    have hin0 : in0 = ea.encode a := List.map_id _
    have hout0 : out0 = cs := List.map_id _
    have h0_stk : (initList tm in0).stk .s0 = ea.encode a := by
      have h1 := initList_stk_eq tm in0; dsimp only [tm, constTreeFinTM2] at h1
      exact h1.trans hin0
    have hp1 := clearStk_evals (constTreeProg cs) .s0 id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l0 .l1 rfl
      (ea.encode a) none (initList tm in0).stk rfl h0_stk
    let S₁ := Function.update (initList tm in0).stk .s0 []
    have hp2 : (flip bind tm.step)^[1] (some ⟨some .l1, none, S₁⟩) =
        some ⟨some .l2, none, (haltList tm out0).stk⟩ := by
      change some (Turing.TM2.stepAux (pushConstStmt .s4 cs.reverse Lbl8.l2) none S₁) = _
      rw [stepAux_pushConstStmt, List.reverse_reverse]
      have hs4 : S₁ .s4 = [] := rfl
      rw [hs4, List.append_nil]
      congr 2; funext k
      cases k <;> simp [S₁, tm, constTreeFinTM2, initList, haltList, Function.update, hout0]
    let ev1 : EvalsTo tm.step (initList tm in0) (some ⟨some .l1, none, S₁⟩) :=
      ⟨(ea.encode a).length + 1, hp1⟩
    let ev2 : EvalsTo tm.step ⟨some .l1, none, S₁⟩ (some ⟨some .l2, none, (haltList tm out0).stk⟩) :=
      ⟨1, hp2⟩
    let ev3 : EvalsTo tm.step ⟨some .l2, none, (haltList tm out0).stk⟩ (some (haltList tm out0)) :=
      ⟨1, rfl⟩
    refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
    omega

def fstTreeProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => .pop .s0 (fun _ _ => none) (.goto fun _ => .l1)
  | .l1 => scanBalancedStmt .s0 .s1 .s2 .l1 .l2
  | .l2 => clearStkStmt .s0 id (fun _ o => o) .l2 .l3
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | _ => .halt

abbrev fstTreeFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := fstTreeProg

noncomputable def PolyComp.fst {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) :
    PolyComp (pairEnc ea eb) ea Prod.fst where
  tm := fstTreeFinTM2
  inputAlphabet := Equiv.refl TreeSym
  outputAlphabet := Equiv.refl TreeSym
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  outputsFun p := by
    let u := ea.encode p.1
    let v := eb.encode p.2
    let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ea eb).encode p)
    let out0 := List.map (Equiv.refl TreeSym).invFun u
    have hin0 : in0 = (.lbr :: u ++ [.rbr]) ++ v := List.map_id _
    have hout0 : out0 = u := List.map_id _
    have h0_stk : (initList fstTreeFinTM2 in0).stk .s0 = (.lbr :: u ++ [.rbr]) ++ v := by
      have h1 := initList_stk_eq fstTreeFinTM2 in0
      dsimp only [fstTreeFinTM2] at h1; exact h1.trans hin0
    have hp1 := splitPair_evals fstTreeProg .s0 .s1 .s2 (by decide) (by decide) (by decide)
      .l0 .l1 .l2 rfl rfl (ea.balanced p.1) v (initList fstTreeFinTM2 in0).stk h0_stk rfl
    have hs1_empty : (initList fstTreeFinTM2 in0).stk .s1 = [] := rfl
    rw [hs1_empty, List.append_nil] at hp1
    let S₁ := Function.update (Function.update (initList fstTreeFinTM2 in0).stk .s0 v) .s1 u.reverse
    have hS₁_s0 : S₁ .s0 = v := by
      dsimp [S₁]; rw [Function.update_of_ne (by decide), Function.update_self]
    have hp2 := clearStk_evals fstTreeProg .s0 id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
      v none S₁ rfl hS₁_s0
    let S₂ := Function.update S₁ .s0 []
    have hS₂_s1 : S₂ .s1 = u.reverse := by
      dsimp [S₂, S₁]; rw [Function.update_of_ne (by decide), Function.update_self]
    have hp3 := revTransfer_evals fstTreeProg .s1 .s4 (by decide) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
      u.reverse none S₂ rfl hS₂_s1
    have hs4_empty : S₂ .s4 = [] := rfl
    rw [hs4_empty, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp3
    have hstk_end : Function.update (Function.update S₂ .s1 []) .s4 u =
        (haltList fstTreeFinTM2 out0).stk := by
      funext k
      cases k <;> simp [S₂, S₁, fstTreeFinTM2, initList, haltList, Function.update, hout0]
    rw [hstk_end] at hp3
    let ev1 : EvalsTo fstTreeFinTM2.step (initList fstTreeFinTM2 in0)
        (some ⟨some .l2, none, S₁⟩) := ⟨u.length + 2, hp1⟩
    let ev2 : EvalsTo fstTreeFinTM2.step ⟨some .l2, none, S₁⟩
        (some ⟨some .l3, none, S₂⟩) := ⟨v.length + 1, hp2⟩
    let ev3 : EvalsTo fstTreeFinTM2.step ⟨some .l3, none, S₂⟩
        (some ⟨some .l4, none, (haltList fstTreeFinTM2 out0).stk⟩) := ⟨u.length + 1, hp3⟩
    let ev4 : EvalsTo fstTreeFinTM2.step
        ⟨some .l4, none, (haltList fstTreeFinTM2 out0).stk⟩
        (some (haltList fstTreeFinTM2 out0)) := ⟨1, rfl⟩
    have hlen : ((pairEnc ea eb).encode p).length = u.length + v.length + 2 := by
      dsimp [pairEnc, u, v]; simp; omega
    refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hlen]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4]
    omega

def sndTreeProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => .pop .s0 (fun _ _ => none) (.goto fun _ => .l1)
  | .l1 => scanBalancedStmt .s0 .s1 .s2 .l1 .l2
  | .l2 => clearStkStmt .s1 id (fun _ o => o) .l2 .l3
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s0 .s1 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | .l4 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l4 .l5
  | _ => .halt

abbrev sndTreeFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := sndTreeProg

noncomputable def PolyComp.snd {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) :
    PolyComp (pairEnc ea eb) eb Prod.snd where
  tm := sndTreeFinTM2
  inputAlphabet := Equiv.refl TreeSym
  outputAlphabet := Equiv.refl TreeSym
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 6
  outputsFun p := by
    let u := ea.encode p.1
    let v := eb.encode p.2
    let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ea eb).encode p)
    let out0 := List.map (Equiv.refl TreeSym).invFun v
    have hin0 : in0 = (.lbr :: u ++ [.rbr]) ++ v := List.map_id _
    have hout0 : out0 = v := List.map_id _
    have h0_stk : (initList sndTreeFinTM2 in0).stk .s0 = (.lbr :: u ++ [.rbr]) ++ v := by
      have h1 := initList_stk_eq sndTreeFinTM2 in0
      dsimp only [sndTreeFinTM2] at h1; exact h1.trans hin0
    have hp1 := splitPair_evals sndTreeProg .s0 .s1 .s2 (by decide) (by decide) (by decide)
      .l0 .l1 .l2 rfl rfl (ea.balanced p.1) v (initList sndTreeFinTM2 in0).stk h0_stk rfl
    have hs1_empty : (initList sndTreeFinTM2 in0).stk .s1 = [] := rfl
    rw [hs1_empty, List.append_nil] at hp1
    let S₁ := Function.update (Function.update (initList sndTreeFinTM2 in0).stk .s0 v) .s1 u.reverse
    have hp2 := clearStk_evals sndTreeProg .s1 id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
      u.reverse none S₁ rfl (Function.update_self ..)
    rw [List.length_reverse] at hp2
    let S₂ := Function.update S₁ .s1 []
    have hS₂_s0 : S₂ .s0 = v := by
      dsimp [S₂, S₁]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
    have hp3 := revTransfer_evals sndTreeProg .s0 .s1 (by decide) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
      v none S₂ rfl hS₂_s0
    have hS₂_s1 : S₂ .s1 = [] := Function.update_self ..
    rw [hS₂_s1, List.append_nil, List.map_id] at hp3
    let S₃ := Function.update (Function.update S₂ .s0 []) .s1 v.reverse
    have hp4 := revTransfer_evals sndTreeProg .s1 .s4 (by decide) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l4 .l5 rfl
      v.reverse none S₃ rfl (Function.update_self ..)
    have hS₃_s4 : S₃ .s4 = [] := rfl
    rw [hS₃_s4, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp4
    have hstk_end : Function.update (Function.update S₃ .s1 []) .s4 v =
        (haltList sndTreeFinTM2 out0).stk := by
      funext k
      cases k <;> simp [S₃, S₂, S₁, sndTreeFinTM2, initList, haltList, Function.update, hout0]
    rw [hstk_end] at hp4
    let ev1 : EvalsTo sndTreeFinTM2.step (initList sndTreeFinTM2 in0)
        (some ⟨some .l2, none, S₁⟩) := ⟨u.length + 2, hp1⟩
    let ev2 : EvalsTo sndTreeFinTM2.step ⟨some .l2, none, S₁⟩
        (some ⟨some .l3, none, S₂⟩) := ⟨u.length + 1, hp2⟩
    let ev3 : EvalsTo sndTreeFinTM2.step ⟨some .l3, none, S₂⟩
        (some ⟨some .l4, none, S₃⟩) := ⟨v.length + 1, hp3⟩
    let ev4 : EvalsTo sndTreeFinTM2.step ⟨some .l4, none, S₃⟩
        (some ⟨some .l5, none, (haltList sndTreeFinTM2 out0).stk⟩) := ⟨v.length + 1, hp4⟩
    let ev5 : EvalsTo sndTreeFinTM2.step
        ⟨some .l5, none, (haltList sndTreeFinTM2 out0).stk⟩
        (some (haltList sndTreeFinTM2 out0)) := ⟨1, rfl⟩
    have hlen : ((pairEnc ea eb).encode p).length = u.length + v.length + 2 := by
      dsimp [pairEnc, u, v]; simp; omega
    refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hlen]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5]
    omega

def dupTreeProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => revTransferStmt (Γ := treeStk5Γ) .s0 .s1 id (.sym .sep) id (fun _ o => o) .l0 .l1
  | .l1 => dupRevTransferStmt (Γ := treeStk5Γ) .s1 .s2 .s4 id (.sym .sep) id (.sym .sep)
      id (fun _ o => o) .l1 .l2
  | .l2 => .push .s4 (fun _ => .rbr) (.goto fun _ => .l3)
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s2 .s1 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | .l4 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l4 .l5
  | .l5 => .push .s4 (fun _ => .lbr) (.goto fun _ => .l6)
  | _ => .halt

abbrev dupTreeFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := dupTreeProg

noncomputable def PolyComp.dup {α : Type} (ea : TreeEnc α) :
    PolyComp ea (pairEnc ea ea) (fun a => (a, a)) where
  tm := dupTreeFinTM2
  inputAlphabet := Equiv.refl TreeSym
  outputAlphabet := Equiv.refl TreeSym
  time := Polynomial.C 4 * Polynomial.X + Polynomial.C 8
  outputsFun a := by
    let u := ea.encode a
    let in0 := List.map (Equiv.refl TreeSym).invFun u
    let out0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ea ea).encode (a, a))
    have hin0 : in0 = u := List.map_id _
    have hout0 : out0 = (.lbr :: u ++ [.rbr]) ++ u := List.map_id _
    have h0_stk : (initList dupTreeFinTM2 in0).stk .s0 = u := by
      have h1 := initList_stk_eq dupTreeFinTM2 in0
      dsimp only [dupTreeFinTM2] at h1; exact h1.trans hin0
    have hp1 := revTransfer_evals dupTreeProg .s0 .s1 (by decide) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l0 .l1 rfl
      u none (initList dupTreeFinTM2 in0).stk rfl h0_stk
    have hs1_0 : (initList dupTreeFinTM2 in0).stk .s1 = [] := rfl
    rw [hs1_0, List.append_nil, List.map_id] at hp1
    let S₁ := Function.update (Function.update (initList dupTreeFinTM2 in0).stk .s0 []) .s1 u.reverse
    have hp2 := dupRevTransfer_evals dupTreeProg .s1 .s2 .s4 (by decide) (by decide) (by decide)
      id (.sym .sep) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l1 .l2 rfl
      u.reverse none S₁ rfl (Function.update_self ..)
    have hs2_1 : S₁ .s2 = [] := rfl
    have hs4_1 : S₁ .s4 = [] := rfl
    simp only [hs2_1, hs4_1, List.append_nil, List.map_id, List.reverse_reverse,
      List.length_reverse] at hp2
    let S₂ := Function.update (Function.update (Function.update S₁ .s1 []) .s2 u) .s4 u
    have hp3 : (flip bind dupTreeFinTM2.step)^[1] (some ⟨some .l2, none, S₂⟩) =
        some ⟨some .l3, none, Function.update S₂ .s4 (.rbr :: u)⟩ := by
      change Turing.TM2.step dupTreeProg ⟨some .l2, none, S₂⟩ = _
      have h2 : S₂ .s4 = u := Function.update_self ..
      simp only [Turing.TM2.step, dupTreeProg, Turing.TM2.stepAux, h2]
      rfl
    let S₃ := Function.update S₂ .s4 (.rbr :: u)
    have hS₃_s2 : S₃ .s2 = u := by
      dsimp [S₃, S₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_self]
    have hp4 := revTransfer_evals dupTreeProg .s2 .s1 (by decide) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
      u none S₃ rfl hS₃_s2
    have hS₃_s1 : S₃ .s1 = [] := by
      dsimp [S₃, S₂]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_self]
    rw [hS₃_s1, List.append_nil, List.map_id] at hp4
    let S₄ := Function.update (Function.update S₃ .s2 []) .s1 u.reverse
    have hp5 := revTransfer_evals dupTreeProg .s1 .s4 (by decide) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l4 .l5 rfl
      u.reverse none S₄ rfl (Function.update_self ..)
    have hS₄_s4 : S₄ .s4 = .rbr :: u := by
      dsimp [S₄, S₃]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
    rw [hS₄_s4, List.map_id, List.reverse_reverse, List.length_reverse] at hp5
    let S₅ := Function.update (Function.update S₄ .s1 []) .s4 (u ++ (.rbr :: u))
    have hp6 : (flip bind dupTreeFinTM2.step)^[1] (some ⟨some .l5, none, S₅⟩) =
        some ⟨some .l6, none, (haltList dupTreeFinTM2 out0).stk⟩ := by
      change Turing.TM2.step dupTreeProg ⟨some .l5, none, S₅⟩ = _
      have h5 : S₅ .s4 = u ++ (.rbr :: u) := Function.update_self ..
      simp only [Turing.TM2.step, dupTreeProg, Turing.TM2.stepAux, h5]
      congr 2; funext k
      cases k <;>
        simp [S₅, S₄, S₃, S₂, S₁, dupTreeFinTM2, initList, haltList, Function.update, hout0,
          List.append_assoc]
    let ev1 : EvalsTo dupTreeFinTM2.step (initList dupTreeFinTM2 in0)
        (some ⟨some .l1, none, S₁⟩) := ⟨u.length + 1, hp1⟩
    let ev2 : EvalsTo dupTreeFinTM2.step ⟨some .l1, none, S₁⟩
        (some ⟨some .l2, none, S₂⟩) := ⟨u.length + 1, hp2⟩
    let ev3 : EvalsTo dupTreeFinTM2.step ⟨some .l2, none, S₂⟩
        (some ⟨some .l3, none, S₃⟩) := ⟨1, hp3⟩
    let ev4 : EvalsTo dupTreeFinTM2.step ⟨some .l3, none, S₃⟩
        (some ⟨some .l4, none, S₄⟩) := ⟨u.length + 1, hp4⟩
    let ev5 : EvalsTo dupTreeFinTM2.step ⟨some .l4, none, S₄⟩
        (some ⟨some .l5, none, S₅⟩) := ⟨u.length + 1, hp5⟩
    let ev6 : EvalsTo dupTreeFinTM2.step ⟨some .l5, none, S₅⟩
        (some ⟨some .l6, none, (haltList dupTreeFinTM2 out0).stk⟩) := ⟨1, hp6⟩
    let ev7 : EvalsTo dupTreeFinTM2.step
        ⟨some .l6, none, (haltList dupTreeFinTM2 out0).stk⟩
        (some (haltList dupTreeFinTM2 out0)) := ⟨1, rfl⟩
    refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
      ev1 ev2) ev3) ev4) ev5) ev6) ev7, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7, u]
    omega

def swapTreeProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => .pop .s0 (fun _ _ => none) (.goto fun _ => .l1)
  | .l1 => scanBalancedStmt .s0 .s1 .s2 .l1 .l2
  | .l2 => revTransferStmt (Γ := treeStk5Γ) .s0 .s3 id (.sym .sep) id (fun _ o => o) .l2 .l3
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | .l4 => .push .s4 (fun _ => .rbr) (.goto fun _ => .l5)
  | .l5 => revTransferStmt (Γ := treeStk5Γ) .s3 .s4 id (.sym .sep) id (fun _ o => o) .l5 .l6
  | .l6 => .push .s4 (fun _ => .lbr) (.goto fun _ => .l7)
  | .l7 => .halt

abbrev swapTreeFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := swapTreeProg

noncomputable def PolyComp.swap {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) :
    PolyComp (pairEnc ea eb) (pairEnc eb ea) Prod.swap where
  tm := swapTreeFinTM2
  inputAlphabet := Equiv.refl TreeSym
  outputAlphabet := Equiv.refl TreeSym
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 8
  outputsFun p := by
    let u := ea.encode p.1
    let v := eb.encode p.2
    let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ea eb).encode p)
    let out0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc eb ea).encode p.swap)
    have hin0 : in0 = (.lbr :: u ++ [.rbr]) ++ v := List.map_id _
    have hout0 : out0 = (.lbr :: v ++ [.rbr]) ++ u := List.map_id _
    have h0_stk : (initList swapTreeFinTM2 in0).stk .s0 = (.lbr :: u ++ [.rbr]) ++ v := by
      have h1 := initList_stk_eq swapTreeFinTM2 in0
      dsimp only [swapTreeFinTM2] at h1; exact h1.trans hin0
    have hp1 := splitPair_evals swapTreeProg .s0 .s1 .s2 (by decide) (by decide) (by decide)
      .l0 .l1 .l2 rfl rfl (ea.balanced p.1) v (initList swapTreeFinTM2 in0).stk h0_stk rfl
    have hs1_0 : (initList swapTreeFinTM2 in0).stk .s1 = [] := rfl
    rw [hs1_0, List.append_nil] at hp1
    let S₁ := Function.update (Function.update (initList swapTreeFinTM2 in0).stk .s0 v) .s1 u.reverse
    have hS₁_s0 : S₁ .s0 = v := by
      dsimp [S₁]; rw [Function.update_of_ne (by decide), Function.update_self]
    have hp2 := revTransfer_evals swapTreeProg .s0 .s3 (by decide) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
      v none S₁ rfl hS₁_s0
    have hs3_1 : S₁ .s3 = [] := rfl
    rw [hs3_1, List.append_nil, List.map_id] at hp2
    let S₂ := Function.update (Function.update S₁ .s0 []) .s3 v.reverse
    have hS₂_s1 : S₂ .s1 = u.reverse := by
      dsimp [S₂, S₁]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
    have hp3 := revTransfer_evals swapTreeProg .s1 .s4 (by decide) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
      u.reverse none S₂ rfl hS₂_s1
    have hs4_2 : S₂ .s4 = [] := rfl
    rw [hs4_2, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp3
    let S₃ := Function.update (Function.update S₂ .s1 []) .s4 u
    have hp4 : (flip bind swapTreeFinTM2.step)^[1] (some ⟨some .l4, none, S₃⟩) =
        some ⟨some .l5, none, Function.update S₃ .s4 (.rbr :: u)⟩ := by
      change Turing.TM2.step swapTreeProg ⟨some .l4, none, S₃⟩ = _
      have h3 : S₃ .s4 = u := Function.update_self ..
      simp only [Turing.TM2.step, swapTreeProg, Turing.TM2.stepAux, h3]
      rfl
    let S₄ := Function.update S₃ .s4 (.rbr :: u)
    have hS₄_s3 : S₄ .s3 = v.reverse := by
      dsimp [S₄, S₃, S₂]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_self]
    have hp5 := revTransfer_evals swapTreeProg .s3 .s4 (by decide) id (.sym .sep) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l5 .l6 rfl
      v.reverse none S₄ rfl hS₄_s3
    have hS₄_s4 : S₄ .s4 = .rbr :: u := Function.update_self ..
    rw [hS₄_s4, List.map_id, List.reverse_reverse, List.length_reverse] at hp5
    let S₅ := Function.update (Function.update S₄ .s3 []) .s4 (v ++ (.rbr :: u))
    have hp6 : (flip bind swapTreeFinTM2.step)^[1] (some ⟨some .l6, none, S₅⟩) =
        some ⟨some .l7, none, (haltList swapTreeFinTM2 out0).stk⟩ := by
      change Turing.TM2.step swapTreeProg ⟨some .l6, none, S₅⟩ = _
      have h5 : S₅ .s4 = v ++ (.rbr :: u) := Function.update_self ..
      simp only [Turing.TM2.step, swapTreeProg, Turing.TM2.stepAux, h5]
      congr 2; funext k
      cases k <;>
        simp [S₅, S₄, S₃, S₂, S₁, swapTreeFinTM2, initList, haltList, Function.update, hout0,
          List.append_assoc]
    let ev1 : EvalsTo swapTreeFinTM2.step (initList swapTreeFinTM2 in0)
        (some ⟨some .l2, none, S₁⟩) := ⟨u.length + 2, hp1⟩
    let ev2 : EvalsTo swapTreeFinTM2.step ⟨some .l2, none, S₁⟩
        (some ⟨some .l3, none, S₂⟩) := ⟨v.length + 1, hp2⟩
    let ev3 : EvalsTo swapTreeFinTM2.step ⟨some .l3, none, S₂⟩
        (some ⟨some .l4, none, S₃⟩) := ⟨u.length + 1, hp3⟩
    let ev4 : EvalsTo swapTreeFinTM2.step ⟨some .l4, none, S₃⟩
        (some ⟨some .l5, none, S₄⟩) := ⟨1, hp4⟩
    let ev5 : EvalsTo swapTreeFinTM2.step ⟨some .l5, none, S₄⟩
        (some ⟨some .l6, none, S₅⟩) := ⟨v.length + 1, hp5⟩
    let ev6 : EvalsTo swapTreeFinTM2.step ⟨some .l6, none, S₅⟩
        (some ⟨some .l7, none, (haltList swapTreeFinTM2 out0).stk⟩) := ⟨1, hp6⟩
    let ev7 : EvalsTo swapTreeFinTM2.step
        ⟨some .l7, none, (haltList swapTreeFinTM2 out0).stk⟩
        (some (haltList swapTreeFinTM2 out0)) := ⟨1, rfl⟩
    have hlen : ((pairEnc ea eb).encode p).length = u.length + v.length + 2 := by
      dsimp [pairEnc, u, v]; simp; omega
    refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
      ev1 ev2) ev3) ev4) ev5) ev6) ev7, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hlen]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7]
    omega

end TruthMines.PerfectCompletenessQPCP
end
