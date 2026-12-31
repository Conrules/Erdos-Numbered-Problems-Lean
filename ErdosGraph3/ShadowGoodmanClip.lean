import ErdosGraph3.ShadowGoodmanSample
import ErdosGraph3.RainbowSquareMoments
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Passing to positive parts in the mixed product

The map x ↦ max(x,0) is 1-Lipschitz. Cauchy–Schwarz
turns the energy of a sample of t² rows into an additive
loss of at most t n³ before division by the sample size.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

variable {t : ℕ}

lemma total_error (a : energy G (t^2) g ≤ ((t^2:ℕ):ℝ) * (size V)^4) :
    ∑ y, ∑ z, |err G (t^2) g y z| ≤ t * (size V)^3 := by
  have b := squares (univ ×ˢ univ)
    (fun p : V × V => |err G (t^2) g p.1 p.2|)
  simp only [sum_product,card_product,card_univ,Nat.cast_mul,sq_abs] at b
  apply le_of_sq_le_sq _ (by unfold size; positivity)
  refine b.trans ?_
  refine (mul_le_mul_of_nonneg_left a (by positivity)).trans ?_
  unfold size
  push_cast
  exact le_of_eq (by ring)

lemma clip {a b u v σ : ℝ} (hs : |σ| = 1) (p : 0 ≤ u) (q : 0 ≤ v) :
    u * (σ * max a 0) ≤ v * (σ * max b 0) + |u*a - v*b| := by
  have h := abs_max_sub_max_le_abs (u*a) (v*b) 0
  have r := (le_abs_self (σ * (max (u*a) 0 - max (v*b) 0))).trans
    (by rw [abs_mul,hs,one_mul]; exact h : _ ≤ |u*a-v*b|)
  have x : max (u*a) 0 = u * max a 0 := by rw [mul_max_of_nonneg _ _ p,mul_zero]
  have y : max (v*b) 0 = v * max b 0 := by rw [mul_max_of_nonneg _ _ q,mul_zero]
  rw [x,y] at r
  linarith only [r]

lemma compare (G : SimpleGraph V) (k : ℕ) (g : V → V → ℝ) :
    size V * score G g 0 univ univ ≤
      (k:ℝ) * score G (diff G) 0 univ univ + ∑ y, ∑ z, |err G k g y z| := by
  simp only [score,zero_add,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun y _ => sum_le_sum fun z _ =>
    clip (sign_abs G y z) (by unfold size; positivity) (by positivity)

#print axioms total_error
#print axioms clip
#print axioms compare
end Bounds1178.Goodman
