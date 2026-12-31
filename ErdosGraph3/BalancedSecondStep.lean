import ErdosGraph3.BalancedSecondMarked

/-!
# Closing the induction with a signed potential

The main correction can have either sign. Its lower bound
by −2L times the weight pays for changing the coefficient
from x+2L to x at a cost of 4L² times the weight divided by x.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma absorb (p : 0 < x) (g : 0 ≤ L) (j : 0 ≤ D) (m : 0 ≤ B)
    (z : -(2*L*D) ≤ c) (e : (x+2*L)*w ≤ c+B*D/x) :
    x*w ≤ c+(B+4*L^2)*D/x := by
  apply le_of_mul_le_mul_left _ (show 0 < x+2*L by positivity)
  have i := mul_le_mul_of_nonneg_left e p.le
  have k := mul_le_mul_of_nonneg_left z g
  have a : x*(B*D/x) = B*D := mul_div_cancel₀ _ p.ne'
  have b : x*((B+4*L^2)*D/x) = (B+4*L^2)*D := mul_div_cancel₀ _ p.ne'
  have y : 0 ≤ L*((B+4*L^2)*D/x) := by positivity
  linarith only [i,k,a,b,y]

lemma sign (v : 1 ≤ r) (p : 2 ≤ t) (u : 0 ≤ A) :
    -(2*factor r*weight r A) ≤ half r + factor r*potential t A := by
  have z : 0 ≤ factor r := by unfold factor; positivity
  have b : 0 ≤ 2/(t:ℝ) := by positivity
  have e : -(2*A) ≤ potential t A := by
    rw [potential_alt]
    linarith only [ratio p,mul_nonneg b (sq_nonneg A)]
  linarith only [half_nonneg v,mul_le_mul_of_nonneg_left e z,
    mul_le_mul_of_nonneg_left (weight_self u v) z]

theorem step (f : Free P R C (t+1) r) (z : 3 ≤ r) (p : 2 ≤ t)
    (h : t ≤ r) (u : 1 ≤ x) (d : (#R:ℝ) ≤ x^r)
    (ih : ∀ i ∈ R, Estimate x r t #(row P C i) (part P R C i)) :
    Estimate x r (t+1) #C (entries P R C) := by
  have v : 0 < x := by linarith
  rw [Estimate,step_cost p]
  refine absorb v (by unfold factor; positivity) ?_ ?_
    (sign (by omega) (by omega) (by unfold width; positivity)) (combine f z p h u d ih)
  · unfold weight width
    positivity
  · have := cost_pos r t
    unfold error factor high
    positivity

#print axioms absorb
#print axioms sign
#print axioms step
end Bounds714.Second
