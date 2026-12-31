import ErdosGraph3.RatioPascalRectangle

/-!
# Two small rectangles near a product hyperbola

Write s ≥ t. Use a 4 by 2 rectangle if s is at most 2k. Otherwise
one step on the short side suffices and 41 steps on the long side
suffice when 41t ≥ 2(k+1).
-/

noncomputable section
namespace Bounds627.Pascal
open Finset SimpleGraph Real Filter RamseyGaps Bounds627
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma reduction (h : s*t ≤ (k+1)^2) (l : 2*k+1 ≤ a*t) :
    (s-a)*t ≤ k^2 := by
  rw [Nat.sub_mul]
  have e : (k+1)^2 = k^2 + (2*k+1) := by ring
  omega

lemma moderate (g : t ≤ s) (h : s*t ≤ (k+1)^2) (l : s ≤ 2*k) :
    R (s+1) (t+1) ≤ 15 * P k := by
  by_cases v : s*t ≤ k^2
  · exact (boundary v).trans (Nat.le_mul_of_pos_left _ (by decide))
  have w : k+1 ≤ s := by
    by_contra! i
    exact v (by rw [pow_two];exact Nat.mul_le_mul (by omega) (by omega))
  have q : k+1 ≤ 2*t := by
    by_contra! i
    have y : 2*t ≤ k := by omega
    exact v (by nlinarith only [Nat.mul_le_mul_right t l,Nat.mul_le_mul_left k y])
  have d : s*(t-2) ≤ k^2 := by
    rw [mul_comm]
    exact reduction (by rwa [mul_comm]) (by omega)
  exact (rectangle (reduction h (by omega : 2*k+1 ≤ 4*t)) d :
    R (s+1) (t+1) ≤ (4+2).choose 4 * P k)

theorem central (g : t ≤ s) (h : s*t ≤ (k+1)^2) (j : 2*(k+1) ≤ 41*t) :
    R (s+1) (t+1) ≤ 42 * P k := by
  rcases le_or_gt s (2*k) with l|l
  · exact (moderate g h l).trans (Nat.mul_le_mul_right _ (by decide))
  have d : s*(t-1) ≤ k^2 := by
    rw [mul_comm]
    exact reduction (by rwa [mul_comm]) (by omega)
  exact (rectangle (reduction h (by omega : 2*k+1 ≤ 41*t)) d :
    R (s+1) (t+1) ≤ (41+1).choose 41 * P k)
#print axioms reduction
#print axioms moderate
#print axioms central
end Bounds627.Pascal
