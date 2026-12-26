import ErdosGraph3.FiveGram
import ErdosGraph3.FivePerm

/-!
# The averaged inequality

The cached entries are replaced with their certified local formulas.
The two price terms vanish, and the vector terms have nonnegative
sum. The result bounds the weighted probability of a rainbow four-set.
-/

namespace Bounds811.Five.Weights
open Finset
variable {V : Type*} [Fintype V] {m : ℕ} (W : Weights m V)
variable {D : Atlas m} {den : ℤ}

theorem total_entry (ok : D.Valid den) :
    W.total (read9 D.entry) = 2 * W.total (lift D.gram) -
      2 * scale * W.total indicator := by
  have e : W.total (read9 D.entry) =
      2 * W.total (lift D.gram) +
      W.total (lift D.adjust) + W.total (step3 (lift D.adjust)) -
      scale * (W.total indicator + W.total (step3 indicator)) := by
    simp only [total,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun v _ => sum_congr rfl fun l _ => ?_
    rcases l with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
    simp only [read9,ok.2.1,Atlas.score,step3,indicator,lift,Atlas.gram,Atlas.adjust]
    ring
  rw [e,W.step3_total,W.step3_total,W.total_adjust ok]
  ring

theorem total_upper (ok : D.Valid den) :
    den * W.total (read10 D.ten) ≤
    -(20 * scale) * W.total (fun _ => 1) := by
  simp only [total,mul_sum]
  refine sum_le_sum fun v _ => sum_le_sum fun l _ => ?_
  rw [mul_one,mul_left_comm,mul_comm (-(20 * scale))]
  apply mul_le_mul_of_nonneg_left _ (W.weight_nonneg _ _)
  rcases l with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
  exact ok.2.2 a b c d e f g h i j

theorem weighted_rainbow (ok : D.Valid den) (hd : 0 ≤ den) :
    (m:ℤ)^10 * (Fintype.card V:ℤ)^5 ≤ den * W.total indicator := by
  have v := W.total_upper ok
  rw [W.ten_total,W.total_entry ok,W.total_one] at v
  have g := mul_nonneg hd (W.total_gram D)
  unfold scale at v
  linarith only [v,g]

#print axioms weighted_rainbow
end Bounds811.Five.Weights
