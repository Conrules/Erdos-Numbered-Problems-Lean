import ErdosGraph3.SizeOccupancy

/-!
# Parameters for the logarithmic gain

Let t ≥ 1 and y = t / (1 + log t). The same test parameter works in both
rounds. We state a convenient elementary sufficient condition in terms of k.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

open Real

variable {t y k n d l : ℝ}

lemma scale_test (ht : 1 ≤ t) (hk : 1 ≤ k) (limit : 4 * k ≤ (1 + log k) * t^2) :
    ∃ y : ℝ, 1 ≤ y ∧ y ≤ t ∧ y * k ≤ t^3 ∧ k ≤ (1 + log y) * t^2 := by
  have p : 0 < t := by linarith
  have q : 0 < k := by linarith
  have a := log_nonneg ht
  have b : 0 < 1 + log t := by linarith
  have c : 3 * k ≤ 2 * log t * t^2 := by
    have e := log_le_sub_one_of_pos (div_pos q (pow_pos p 2))
    rw [log_div q.ne' (pow_pos p 2).ne', log_pow] at e
    norm_num at e
    have f := mul_le_mul_of_nonneg_right e (sq_nonneg t)
    rw [add_mul,sub_mul (k / t^2),div_mul_cancel₀ _ (pow_pos p 2).ne'] at f
    linarith
  have r : log (1 + log t) ≤ 1 + log t / 3 := by
    have h := log_le_sub_one_of_pos (show 0 < (1 + log t) / 3 by positivity)
    rw [log_div b.ne' (by norm_num)] at h
    have e : log 3 ≤ (3:ℝ) / 2 := by
      have v := log_le_sub_one_of_pos (show (0:ℝ) < 3 / 2 by norm_num)
      rw [log_div (by norm_num) (by norm_num)] at v
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  refine ⟨t / (1 + log t),?_,?_,?_,?_⟩
  · rw [le_div_iff₀ b]
    linarith [log_le_sub_one_of_pos p]
  · rw [div_le_iff₀ b]
    nlinarith
  · rw [div_mul_eq_mul_div,div_le_iff₀ b]
    have h := mul_le_mul_of_nonneg_left c p.le
    linarith [pow_pos p 3,mul_nonneg a (pow_pos p 3).le]
  · rw [log_div p.ne' b.ne']
    linarith [mul_le_mul_of_nonneg_right r (sq_nonneg t)]

lemma scaled_order (hy : 1 ≤ y) (lim : k ≤ (1 + log y) * t^2)
    {s e : ℝ} (he : 0 ≤ e) (h : (1 + log y) * s ≤ 2*k*e) :
    s ≤ 2*t^2*e := by
  have yl := log_nonneg hy
  apply le_of_mul_le_mul_left _ (show 0 < 1 + log y by linarith)
  linarith only [h,mul_le_mul_of_nonneg_right lim he]

lemma couple (ht : 1 ≤ t) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (a : n ≤ 6*t^5 + 4*t^2*d)
    (b : d ≤ 6*t^3 + 4*t^2*l)
    (c : d*l^2 ≤ 12*n) : n ≤ 160*t^5 := by
  have p : 0 < t := by linarith
  by_contra! bad
  have e : 5*n ≤ 21*t^2*d := by linarith [pow_pos p 5]
  have f : d ≤ 5*t^2*l := by
    apply le_of_mul_le_mul_left _ (pow_pos p 2)
    linarith [mul_le_mul_of_nonneg_left b (sq_nonneg t),pow_pos p 5]
  have r : (5*n)^3 ≤ 21^3*25*t^10*(12*n) := by
    calc
      _ ≤ (21*t^2*d)^3 := pow_le_pow_left₀ (by positivity) e _
      _ = 21^3*t^6*d*d^2 := by ring
      _ ≤ 21^3*t^6*d*(5*t^2*l)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd f 2) (by positivity)
      _ = 21^3*25*t^10*(d*l^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left c (by positivity)
  have np : 0 < n := lt_trans (by positivity) bad
  have z := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ bad (by positivity) (by decide : 2 ≠ 0)) np
  linarith only [r,z,show 0 < t^10 * n by positivity]

#print axioms scale_test
#print axioms scaled_order
#print axioms couple
end Bounds567
