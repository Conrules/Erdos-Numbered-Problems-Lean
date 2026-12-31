import ErdosGraph3.GapTraceMaximum

/-!
# Taking logarithms of the degree estimate

Apply log u ≤ u−1 after normalization. This transfers
the upper bound on the weighted sum to a lower bound
on the mean closed degree into a maximum blue clique.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

lemma log_sum {f : V → ℝ} (i : S.Nonempty) (h : ∀ x ∈ S, 0 < f x)
    (q : 0 < t) (l : ∑ x ∈ S, f x ≤ t) :
    (#S:ℝ) * log #S + (∑ x ∈ S, log (f x)) ≤ #S * log t := by
  have u : 0 < (#S:ℝ) := Nat.cast_pos.mpr (card_pos.mpr i)
  have a (x : V) (j : x ∈ S) :
      log #S + log (f x) - log t ≤ (#S:ℝ)/t * f x - 1 := by
    have p := h x j
    rw [div_mul_eq_mul_div,←log_mul u.ne' p.ne',←log_div (by positivity) q.ne']
    exact log_le_sub_one_of_pos (by positivity)
  have w := sum_le_sum a
  rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,sum_sub_distrib,←mul_sum,
    sum_const] at w
  simp only [nsmul_eq_mul,mul_one] at w
  have r := mul_le_mul_of_nonneg_left l (div_pos u q).le
  rw [div_mul_cancel₀ _ q.ne'] at r
  linarith only [w,r]

lemma entropy (i : S.Nonempty) (q : 0 < p)
    (h : mass G S B p ≤ (1+p)^(k+k)) :
    (#S:ℝ)*log #S + (∑ x ∈ S, (#(ball G B x):ℝ)) * (2*log p) ≤
      #S * (2*k*log (1+p)) := by
  unfold mass at h
  have l := log_sum i (fun _ _ => by positivity) (by positivity) h
  simp only [log_pow,Nat.cast_ofNat,←sum_mul,Nat.cast_add] at l
  linarith only [l]
#print axioms log_sum
#print axioms entropy
end RamseyGaps.Trace
