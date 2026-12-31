import ErdosGraph3.SkewTaylorIntegrate

/-!
# Entropy between a quadratic and a quartic

The quartic remainder is controlled uniformly up to imbalance a,
where a may be any number strictly below one.
-/

noncomputable section
namespace Bounds563.Taylor
open Finset Filter Real Bounds563 Bounds563.Entropy
open scoped Classical

variable {n m r t k j : ℕ} {α β c d p q u v x y z a b : ℝ}

lemma origin : rate (tol 0) = 0 := by simp [rate,tol]

theorem envelope (l : 0 ≤ x) (q : x ≤ a) (b : a < 1) :
    rate (tol x) ≤ x^2/2 + 1/(1-a^2) * x^4/12 := by
  let C := 1/(1-a^2)
  let g := fun t => t^2/2 + C*t^4/12 - rate (tol t)
  have j : 0 ≤ g 0 := by simp [g,origin]
  refine sub_nonneg.mp (at_zero (g := g) l j ?_)
  intro t ht
  have p := ht.2.trans q
  have v := odds_upper ht.1 p b
  have d := ((hasDerivAt_id' t).pow 2).div_const 2
  have e := (((hasDerivAt_id' t).pow 4).const_mul C).div_const 12
  refine ⟨_,?_,(d.add e).sub (deriv_rate ht.1 (p.trans_lt b))⟩
  norm_num
  change odds t ≤ t + C*t^3/3 at v
  linarith only [v]

lemma odds_lower (l : 0 ≤ x) (b : x < 1) : x ≤ odds x := by
  have u := sum_range_le_log_div l b 1
  rw [log_div (by linarith) (by linarith)] at u
  norm_num at u
  unfold odds
  linarith only [u]

theorem quadratic (l : 0 ≤ x) (b : x < 1) : x^2/2 ≤ rate (tol x) := by
  let g := fun t => rate (tol t) - t^2/2
  have j : 0 ≤ g 0 := by simp [g,origin]
  refine sub_nonneg.mp (at_zero (g := g) l j ?_)
  intro t ht
  have d := ((hasDerivAt_id' t).pow 2).div_const 2
  refine ⟨_,?_,(deriv_rate ht.1 (ht.2.trans_lt b)).sub d⟩
  norm_num
  linarith only [odds_lower ht.1 (ht.2.trans_lt b)]
#print axioms envelope
#print axioms quadratic
end Bounds563.Taylor
