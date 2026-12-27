import ErdosGraph3.FiveTransfer
import ErdosGraph3.FiveAverage

/-!
# Weighted host counts

The price terms need only have nonnegative sums. This is essential
when the number of colours is larger than the threshold. The ten
nine-edge contributions have equal totals by slot permutation.
-/

namespace Bounds811.Five.Weights
open Finset
variable {V : Type*} [Fintype V] {m : ℕ} (W : Weights m V)
  {D : Atlas m} {k : Host} {den : ℤ}

theorem adjustment_nonneg (ok : D.Works k den)
    (s : Tri m) (x y z : V) : 0 ≤ quadratic D.adjust s (W.profile x y z) := by
  rcases s with ⟨a,b,c⟩
  refine sum_nonneg ?_
  rintro ⟨d,e,f⟩ _
  rw [Fintype.sum_prod_type]
  have h : ∀ i, ∑ p : C m × C m, W.profile x y z (d,e,f) * W.profile x y z (i,p) *
      D.adjust (a,b,c) (d,e,f) (i,p) =
      W.profile x y z (d,e,f) * ((Fintype.card V:ℤ) * (m:ℤ)^2) * D.price a b c d e f i := by
    intro i
    change ∑ p : C m × C m, W.profile x y z (d,e,f) * W.profile x y z (i,p) *
      D.price a b c d e f i = _
    rw [← sum_mul,← mul_sum,W.fixed_first]
  simp_rw [h]
  rw [← mul_sum]
  have c0 : 0 ≤ W.profile x y z (d,e,f) := sum_nonneg fun _ _ => W.column_nonneg _ _ _ _ _
  exact mul_nonneg (by positivity) (ok.1 _ _ _ _ _ _)

theorem total_price (ok : D.Works k den) : 0 ≤ W.total (lift D.adjust) := by
  rw [W.total_lift]
  exact sum_nonneg fun s _ => sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (by positivity) (W.triangle_nonneg _ _ _ _))
      (W.adjustment_nonneg ok s x y z)

theorem host_entry (ok : D.Works k den) :
    W.total (read9 D.entry) = 2 * W.total (lift D.gram) +
      2 * W.total (lift D.adjust) - 2 * scale * W.total k.signal := by
  rw [show 2 * W.total (lift D.adjust) = W.total (lift D.adjust) +
      W.total (step3 (lift D.adjust)) by rw [W.step3_total,two_mul]]
  simp only [total,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun v _ => sum_congr rfl fun l _ => ?_
  rcases l with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
  simp only [Host.signal,read9,ok.2.1,Atlas.cost,step3,lift,Atlas.gram,Atlas.adjust]
  ring

theorem weighted_host (ok : D.Works k den) (hd : 0 ≤ den) :
    (m:ℤ)^10 * (Fintype.card V:ℤ)^5 ≤ den * W.total k.signal := by
  have v : den * W.total (read10 D.ten) ≤ -(20 * scale) * W.total (fun _ => 1) := by
    simp only [total,mul_sum]
    refine sum_le_sum fun v _ => sum_le_sum fun l _ => ?_
    rw [mul_one,mul_left_comm,mul_comm (-(20 * scale))]
    apply mul_le_mul_of_nonneg_left _ (W.weight_nonneg _ _)
    rcases l with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
    exact ok.2.2 a b c d e f g h i j
  rw [W.ten_total,W.host_entry ok,W.total_one] at v
  have g := mul_nonneg hd (W.total_gram D)
  have p := mul_nonneg hd (W.total_price ok)
  unfold scale at v
  linarith only [v,g,p]

#print axioms weighted_host
end Bounds811.Five.Weights
