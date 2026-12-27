import ErdosGraph3.BipartiteLow
import ErdosGraph3.BipartiteDiagonal

/-!
# A third-moment range for problem 558

Suppose k ≥ 3, t ≥ 1, t+16 ≤ 4k, and t(k−1)+1 is not a square.
Then the Ramsey number of K(2,t+1) with k colours is at most
t k² + k. At the endpoint t=4k−16 the nonsquare condition holds
automatically for k ≥ 6.

The key input is the nonnegative third moment of the low
adjacency block. Subtracting the residual and the constant
summands and applying two matrix square inequalities eliminates
the dimension of the residual space.
-/

namespace Bounds558
open Extremal
variable {k t : ℕ}

theorem upper_four (hk : 3 ≤ k) (ht : 1 ≤ t)
    (range : t+16 ≤ 4*k) (irr : ¬ IsSquare (t*(k-1)+1)) :
    Forces k 2 (t+1) (t*k^2+k) := by
  by_cases small : t < k
  · exact upper_all hk ht small
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show t*(m+1)^2+(m+1) = size m t by unfold size top; ring]
  apply uniform (by omega) ht
  intro G _ h
  obtain ⟨H,b,w⟩ := h.frame
  apply w.cube irr (by have := w.extra; omega)
  have h1 : (t-b)^2 ≤ t^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  have h2 : t+12 ≤ 4*m := by omega
  linarith only [h1, Nat.sub_le t b, Nat.mul_le_mul_left t h2]

theorem endpoint_four (hk : 6 ≤ k) (hr : t+16 = 4*k) :
    Forces k 2 (t+1) (t*k^2+k) := by
  apply upper_four (by omega) (by omega) hr.le
  rintro ⟨x,e⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [Nat.succ_sub_one] at e
  have h : x^2 + 8 + 12*m = 4*m^2+9 := by
    linarith only [e,congrArg (fun z => z*m) hr]
  rcases le_or_gt (x+4) (2*m) with g|g
  · nlinarith [Nat.pow_le_pow_left g 2]
  · have u : 2*m ≤ x+3 := by omega
    nlinarith [Nat.pow_le_pow_left u 2]

theorem ten_twentyfive : Forces 10 2 25 2410 :=
  endpoint_four (k := 10) (t := 24) (by decide) (by decide)

theorem seventeen_fiftythree : Forces 17 2 53 15045 :=
  endpoint_four (k := 17) (t := 52) (by decide) (by decide)

#print axioms upper_four
#print axioms endpoint_four
#print axioms ten_twentyfive
#print axioms seventeen_fiftythree
end Bounds558
