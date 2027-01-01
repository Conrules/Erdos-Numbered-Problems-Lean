import ErdosGraph3.StarCopiesJoin

/-!
# Trade the tolerance against the moment order

Relax the upper tolerance inside each Gram argument to b+a/q,
where a is the current lower tolerance. This gives a constant
ratio gap at q=1. Taking q equal to the tree height instead
preserves a quadratic final tolerance.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

def radius (q : ℝ) (m : ℕ) (b : ℝ) := (2*(4+3/q)^m-1)*b

def extra (q a b : ℝ) := b+a/q

lemma initial (q b : ℝ) : radius q 0 b = b := by norm_num [radius]

lemma room (h : 0 < q) (v : 0 ≤ b) (m : ℕ) : b ≤ radius q m b := by
  have s := one_le_pow₀ (n := m) (show (1:ℝ) ≤ 4+3/q by
    linarith only [show 0 ≤ 3/q by positivity])
  exact le_mul_of_one_le_left v (by linarith only [s])

lemma advance (h : 0 < q) (v : 0 ≤ b) (m : ℕ) :
    4*radius q m b + 3*extra q (radius q m b) b ≤ radius q (m+1) b := by
  unfold extra radius
  rw [pow_succ]
  field_simp
  nlinarith only [v]

lemma gap (h : 0 < q) (u : 0 ≤ a) (v : 0 < b) :
    (2*a + extra q a b)/(2*a + 3*extra q a b) ≤ exp (-1/(q+2)) := by
  have t : 0 < extra q a b := by unfold extra; positivity
  have y : a ≤ q * extra q a b := by
    rw [extra,mul_add,mul_div_cancel₀ _ h.ne']
    linarith only [mul_nonneg h.le v.le]
  refine le_trans ?_ (add_one_le_exp _)
  rw [div_le_iff₀ (by positivity),add_mul,one_mul,←sub_le_iff_le_add,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [y,t]

lemma decay (h : 0 < q) (u : 0 ≤ a) (v : 0 < b) (p : ℕ) :
    ((2*a + extra q a b)/(2*a + 3*extra q a b))^p ≤ exp (-(p:ℝ)/(q+2)) := by
  have t : 0 < extra q a b := by unfold extra; positivity
  refine (pow_le_pow_left₀ (by positivity) (gap h u v) p).trans_eq ?_
  rw [←exp_nat_mul,←mul_div_assoc,mul_neg_one]

#print axioms advance
#print axioms decay
end Bounds562.Star.Copies
