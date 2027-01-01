import ErdosGraph3.LocalDensityGreedy

/-!
# A logarithmic improvement for bounded books

Use the degree weights from Erdős 159. In the range of the
square-root lower bound the finite estimate gains a factor
of order the square root of the logarithm.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open Bounds544.Shearer (deg)
open Bounds159.Weight (Book f excess bound weight decreasing excess_eq shifted)

theorem book_weight (h : Book G S p) (g : Limited Gᶜ S k) :
    #S * f p (k*p) ≤ (k:ℝ) := by
  have a : (∑ _ ∈ S, f p (k*p)) ≤ weight p G S :=
    sum_le_sum fun _ i => decreasing p (book_degree h g i)
  rw [sum_const,nsmul_eq_mul] at a
  exact a.trans (bound h g)

theorem book_log (h : Book G S p) (g : Limited Gᶜ S k) (u : 1 ≤ k) :
    #S * log (((k:ℝ)*p+2)/(p+2)) ≤ k * ((k:ℝ)*p-p) := by
  have l : p ≤ k*p := by simpa using Nat.mul_le_mul_right p u
  have a := shifted l
  have t := Bounds159.Weight.excess_nonneg p (k*p)
  have b := mul_le_mul_of_nonneg_right (book_weight h g) t
  have e := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) #S)
  rw [excess_eq l,Nat.cast_mul] at b e
  linarith only [e,b]

theorem log_order (h : Book G S p) (g : Limited Gᶜ S k) (v : 1 ≤ p) (u : 1 ≤ k) :
    #S * (log k - log 3) ≤ p * (k:ℝ)^2 := by
  have a : (1:ℝ) ≤ p := by exact_mod_cast v
  have b : (0:ℝ) < k := by exact_mod_cast u
  have c : log k - log 3 ≤ log (((k:ℝ)*p+2)/(p+2)) := by
    rw [← log_div b.ne' (by norm_num)]
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [b,a]
  linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) #S),
    book_log h g u,show 0 ≤ (k:ℝ)*p by positivity]
#print axioms book_weight
#print axioms book_log
#print axioms log_order
end Bounds667
