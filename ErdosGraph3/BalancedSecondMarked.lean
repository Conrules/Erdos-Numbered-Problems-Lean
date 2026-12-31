import ErdosGraph3.BalancedSecondAverageCost
import ErdosGraph3.BalancedSecondForwardScale

/-!
# Sum the induction hypothesis over marked rows

The estimates in the two orientations of the matrix produce
a single inequality. The coefficient x+2L appears because
the correction contains a linear term of slope −2L.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

theorem sum_inductive (v : 1 ≤ r) (u : 0 < x) (d : (#R:ℝ) ≤ x^r)
    (ih : ∀ i ∈ R, Estimate x r t #(row P C i) (part P R C i)) :
    x*(localMean P R C x r t - density x r (t+1) (entries P R C)) ≤
      half r + factor r*averaged P R C x r t (potential t) +
        cost r t * averaged P R C x r t (weight r)/x := by
  have e := avg_mono u.le r (f := fun i =>
    x*(density x r t (part P R C i)-sizes P C x t i))
    (g := fun i => half r + factor r*potential t (sizes P C x t i) +
      cost r t * weight r (sizes P C x t i)/x) ih
  rw [avg_mul,avg_sub,first,avg_add,avg_add,avg_mul,avg_div,avg_mul] at e
  exact e.trans (add_le_add (add_le_add (avg_const u d (half_nonneg v)) le_rfl) le_rfl)

theorem combine (f : Free P R C (t+1) r) (z : 3 ≤ r) (p : 2 ≤ t)
    (h : t ≤ r) (u : 1 ≤ x) (d : (#R:ℝ) ≤ x^r)
    (ih : ∀ i ∈ R, Estimate x r t #(row P C i) (part P R C i)) :
    (x+2*factor r)*(density x r (t+1) (entries P R C)-width x (t+1) #C) ≤
      half r + factor r*potential (t+1) (width x (t+1) #C) +
      (high r + factor r*error r + cost r t*high r)*weight r (width x (t+1) #C)/x := by
  have g : 0 < x := by linarith
  have b := local_lower f z (by omega) h u d
  have c := sum_inductive (by omega) g d ih
  have w := avg_weight f h u d
  have j := potential_step p (avg_potential p g d P C)
    (second_moment f z (by omega) h u d) (by unfold error high weight width; positivity)
  have k := mul_le_mul_of_nonneg_left j (by unfold factor; positivity : 0 ≤ factor r)
  have l := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w (cost_pos r t)) g.le
  simp only [div_eq_mul_inv] at b c k l ⊢
  linarith only [b,c,k,l]

#print axioms sum_inductive
#print axioms combine
end Bounds714.Second
