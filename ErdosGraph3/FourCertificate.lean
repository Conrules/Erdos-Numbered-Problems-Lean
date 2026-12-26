import ErdosGraph3.FourMargins

/-!
# A positive rainbow density in the eleven-colour model

After all six independent labels are summed out, the total weight at
each vertex tuple is exactly 11^6. The constants in the inequality
are integers; the resulting rainbow proportion is at least 180/61831.
-/

namespace Bounds811.Four
open Finset
variable {V : Type*} [Fintype V]

namespace Weights
variable (W : Weights V)

theorem weight_sum (v : Quad V) : ∑ l, W.weight v l = 11^6 := by
  rcases v with ⟨x,y,z,t⟩
  simp only [Fintype.sum_prod_type,weight,← mul_sum,← sum_mul,W.unit]
  norm_num

theorem as_tuples (F : Form) :
    W.total F = ∑ v, ∑ l, W.weight v l*read F l := by
  unfold total hist
  simp_rw [sum_mul]
  rw [sum_comm]

theorem const_weight (k : ℤ) :
    W.total (fun _ _ _ _ _ _ => k) = (Fintype.card V:ℤ)^4*11^6*k := by
  rw [W.as_tuples]
  simp only [read,← sum_mul,W.weight_sum,sum_const,card_univ,nsmul_eq_mul,
    Quad,Fintype.card_prod,Int.natCast_mul]
  ring

theorem lower_score : (Fintype.card V:ℤ)^4*11^6*9000 ≤ W.total score := by
  have e : score = plus (fun _ _ _ _ _ _ => 9000) (lift diff) := by
    funext a b c d e f
    exact add_assoc _ _ _
  rw [e,W.total_plus,W.const_weight]
  exact le_add_of_nonneg_right W.total_diff

theorem rainbow_weight :
    180*(Fintype.card V:ℤ)^4*11^6 ≤ 61831*W.total rainbow := by
  linarith only [W.lower_score,W.certificate_upper]

#print axioms rainbow_weight
end Weights
end Bounds811.Four
