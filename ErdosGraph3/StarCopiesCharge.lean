import ErdosGraph3.StarCopiesPrice

/-!
# Uniform cost per merge

Allocate 4 exp(-margin) to each internal vertex and one more
upper test to the final result. The total stays within exp(-R).
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

lemma upper_small (v : 0 < b) (u : b ≤ 1) (w : 0 ≤ L)
    (y : price q n L b R ≤ H) : tail H b ≤ exp (-margin n R) := by
  apply (tail_cap v w n H).trans
  rw [exp_le_exp]
  unfold price at y
  linarith only [y,mul_nonneg (Nat.cast_nonneg (α := ℝ) (order q n R)) (loss_nonneg n v u w)]

lemma expensive (v : 0 < b) (w : 0 ≤ L) (y : price q n L b R ≤ H) (g : b ≤ d) :
    ((top n L+1)/d)^(order q n R) * tail H b ≤ exp (-margin n R) := by
  have e : 0 ≤ top n L + 1 := by unfold top; positivity
  have j := v.trans_le g
  have t := (div_le_div_of_nonneg_left e v g).trans (loss_cap n v w)
  have l : 0 ≤ tail H b := by unfold tail; positivity
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) t (order q n R))
    (tail_cap v w n H) l (by positivity)).trans
  rw [←exp_nat_mul,←exp_add,exp_le_exp]
  unfold price at y
  linarith only [y]

theorem charge (h : 0 < q) (u : 0 ≤ a) (v : 0 < b) (w : 0 ≤ L)
    (y : price q n L b R ≤ H) :
    2*(((2*a + extra q a b)/(2*a + 3*extra q a b))^(order q n R) +
      ((top n L+1)/(2*a + 3*extra q a b))^(order q n R) * tail H b) ≤
      4*exp (-margin n R) := by
  have j : b ≤ 2*a + 3*extra q a b := by
    unfold extra
    linarith only [v,u,div_nonneg u h.le]
  linarith only [expensive v w y j,(decay h u v (order q n R)).trans (drive h n R)]

lemma pay (v : 0 < n) (R : ℝ) :
    exp (-margin n R) + (n-1:ℝ)*(4*exp (-margin n R)) ≤ exp (-R) := by
  have j : 4*n*exp (-margin n R) = exp (-R) := by
    rw [margin,show -(R+log (4*n)) = -R-log (4*n) by ring,exp_sub,exp_log (by positivity)]
    field_simp
  linarith only [j,exp_pos (-margin n R)]

#print axioms upper_small
#print axioms charge
#print axioms pay
end Bounds562.Star.Copies
