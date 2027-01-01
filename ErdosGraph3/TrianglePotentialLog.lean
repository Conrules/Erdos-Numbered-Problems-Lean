import ErdosGraph3.TrianglePotentialIncrement

/-!
# A finite logarithmic upper bound for R(3,k+1)

The logarithm is natural. Keeping the shift by two gives
R(3,k+1) (log(k+2) − 1) ≤ k² for all k at least two.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

lemma logarithm (p : 2 ≤ n) : log (n+2:ℝ)-1 ≤ ((n:ℝ)-1)*f n := by
  induction n, p using Nat.le_induction with
  | base =>
    rw [Nat.cast_ofNat,show (2+2:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    norm_num [f]
    linarith only [log_two_lt_d9]
  | succ n p ih =>
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    linarith only [ih,log_increment n,increment n]

theorem explicit_bound (p : 2 ≤ k) :
    ((R 3 (k+1):ℝ)-1) * (log (k+2:ℝ) - 1) ≤ k*((k:ℝ)-1) := by
  have q : 0 < R 3 (k+1) := by
    have t : Avoid (⊥ : SimpleGraph (Fin 0)) ∅ 2 k := by
      constructor <;> intro T i _ <;> rw [subset_empty.mp i,card_empty] <;> omega
    simpa only [card_empty] using t.small
  have a := mul_le_mul_of_nonneg_left (logarithm p)
    (sub_nonneg.mpr (by exact_mod_cast q : (1:ℝ) ≤ R 3 (k+1)))
  refine a.trans ?_
  rw [mul_left_comm,mul_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (ramsey k)
    (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega)))

theorem upper (p : 2 ≤ k) :
    (R 3 (k+1):ℝ) * (log (k+2:ℝ) - 1) ≤ (k:ℝ)^2 := by
  linarith only [explicit_bound p,log_le_sub_one_of_pos (show 0 < (k+2:ℝ) by positivity)]

#print axioms logarithm
#print axioms explicit_bound
#print axioms upper
end Bounds544.Shearer
