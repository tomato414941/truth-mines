module

public import TruthMines.Results.AverageTrace.NativeDeletion

/-!
# Complex tests and exact deconvolution
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {ι : Type} {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}

lemma trace_empty (p : Parameter) (f : List ι → ℝ) : (trace p []).E f = f [] := rfl

lemma trace_cons (p : Parameter) (a : ι) (x : List ι) (f : List ι → ℝ) :
    (trace p (a::x)).E f = p.d * (trace p x).E f +
      rate p * (trace p x).E (fun y => f (a::y)) := by
  simp [trace,eval_push,sample_succ,coin_mean,selectBits]

def cm (P : Experiment ι) (f : ι → ℂ) : ℂ :=
  ⟨P.E fun x => (f x).re,P.E fun x => (f x).im⟩

lemma cm_sub (P : Experiment ι) (f g : ι → ℂ) :
    cm P (fun x => f x-g x) = cm P f-cm P g := by
  apply Complex.ext <;> simp [cm,P.sub]

lemma cm_bound {P : Experiment ι} {f : ι → ℂ} (h : ∀ x, 0 < P.mass x → ‖f x‖ ≤ B) :
    ‖cm P f‖ ≤ B := by
  obtain ⟨s,hs⟩ := P.expand
  have he : cm P f = ∑ x ∈ s, (P.mass x:ℂ)*f x := by
    apply Complex.ext <;> simp [cm,hs,Complex.re_sum,Complex.im_sum]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← P.const B,hs]
  refine sum_le_sum fun x _ => ?_
  rw [norm_rmul _ (P.mass_nonneg _)]
  rcases (P.mass_nonneg x).eq_or_lt with hn | hp
  · rw [← hn,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hp) hp.le

def observed (p : Parameter) (f : Bits → ℂ) (k : ℕ) (x : Bits) :=
  cm (trace p x) (fun u => f (u.drop k))

lemma observed_cons (p : Parameter) (f : Bits → ℂ) (k : ℕ) (x : Bits) (a : Sym) :
    observed p f (k+1) (a::x) =
      p.d * observed p f (k+1) x + rate p * observed p f k x := by
  apply Complex.ext <;> simp only [observed,cm,trace_cons,List.drop_succ_cons,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]

lemma cm_append (p : Parameter) (x : List ι) (a : ι) (g : List ι → ℂ) :
    cm (trace p (x++[a])) g = cm (trace p x)
      (fun l => p.d*g l + rate p*g (l++[a])) := by
  apply Complex.ext <;> simp only [cm,trace_append,trace_cons,trace_empty,List.append_nil,
    Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]

/-- The ordinary trace experiment agrees with the native iid mask law on
every complex test, including alphabets that are not finite. -/
lemma cm_trace_native (p : Parameter) (f : List ι → ℂ) (x : List ι) :
    cm (trace p x) f =
      TruthMines.Core.InformationTheory.DeletionChannel.complexMean (nativeMaskLaw p) x f := by
  induction x generalizing f with
  | nil =>
    apply Complex.ext <;>
      simp [cm, trace_empty]
  | cons a x ih =>
    have h : cm (trace p (a :: x)) f =
        p.d * cm (trace p x) f + rate p * cm (trace p x) (fun y => f (a :: y)) := by
      apply Complex.ext <;>
        simp [cm, trace_cons, Complex.add_re, Complex.add_im,
          Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [h, ih, ih,
      TruthMines.Core.InformationTheory.DeletionChannel.complexMean_cons] <;> rfl

lemma unbiased (p : Parameter) (f : List ι → ℂ) (x : List ι) :
    cm (trace p x) (invTest p f) = f x := by
  rw [cm_trace_native]
  exact TruthMines.Core.InformationTheory.DeletionChannel.inverse_unbiased
    (nativeMaskLaw p) (rate_pos p) f x

@[simp] lemma observed_zero (p : Parameter) (f : Bits → ℂ) (x : Bits) :
    observed p (invTest p f) 0 x = f x := by simp [observed,unbiased]

end

end TruthMines.Results.AverageTrace
