import ErdosGraph3.BipartiteWindow
import ErdosGraph3.BipartiteDiagonal

/-!
# Extending the upper bound over an interval of linear width

For k >= 3, t = k+1+x and x >= 1, assume

    (k^2+x^2)^2 <= k^3 t,   x <= k,   t(k-1)+1 is not a square.

Then R_k(K(2,t+1)) <= t k^2 + k. Both numerical inequalities
hold throughout 20x <= 9k. The proof uses the integral
second moment on the full high-by-low rectangle.
-/

namespace Bounds558
open Extremal
variable {k t x : ℕ}

theorem upper_window (hk : 3 ≤ k) (e : t = k+1+x) (xp : 1 ≤ x)
    (xk : x ≤ k) (fit : (k^2+x^2)^2 ≤ k^3*t)
    (irr : ¬ IsSquare (t*(k-1)+1)) : Forces k 2 (t+1) (t*k^2+k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show t*(m+1)^2+(m+1) = size m t by unfold size top; ring]
  apply uniform (by omega) (by omega)
  intro G _ h
  obtain ⟨H,b,w⟩ := h.frame
  exact w.window xp e xk irr fit

theorem upper_cubic (hk : 3 ≤ k) (e : t = k+1+x) (xp : 1 ≤ x)
    (fit : x^3+2*k^2*x ≤ k^3) (irr : ¬ IsSquare (t*(k-1)+1)) :
    Forces k 2 (t+1) (t*k^2+k) := by
  have xk : x ≤ k := by
    by_contra! u
    have r := Nat.pow_lt_pow_left u (by decide : 3 ≠ 0)
    omega
  apply upper_window hk e xp xk _ irr
  rw [e]
  linarith only [Nat.mul_le_mul_right x fit,Nat.zero_le (k^3)]

theorem upper_ratio (hk : 3 ≤ k) (ht : 1 ≤ t) (fit : 20*t ≤ 29*k+20)
    (irr : ¬ IsSquare (t*(k-1)+1)) : Forces k 2 (t+1) (t*k^2+k) := by
  by_cases a : t < k
  · exact upper_all hk ht a
  by_cases b : t = k
  · subst t
    rw [← pow_succ']
    exact upper_diagonal hk
  by_cases c : t = k+1
  · have f : t*(k-1)+1 = k*k := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [c,Nat.succ_sub_one,Nat.succ_eq_add_one]
      ring
    exact False.elim (irr ⟨k,f⟩)
  let x := t-(k+1)
  have v : 20*x ≤ 9*k := by unfold x; omega
  apply upper_cubic (x := x) hk (by unfold x; omega) (by unfold x; omega) _ irr
  have u := Nat.pow_le_pow_left v 3
  have w := Nat.mul_le_mul_right (k^2) v
  linarith only [u,w,Nat.zero_le (k^3)]

theorem seven_twelve : Forces 7 2 12 546 :=
  upper_ratio (k := 7) (t := 11) (by decide) (by decide) (by decide)
    (by rintro ⟨a,e⟩; rcases le_or_gt a 8 with w|w <;> nlinarith)

theorem thirteen_twenty : Forces 13 2 20 3224 :=
  upper_ratio (k := 13) (t := 19) (by decide) (by decide) (by decide)
    (by rintro ⟨a,e⟩; rcases le_or_gt a 15 with w|w <;> nlinarith)

#print axioms upper_window
#print axioms upper_cubic
#print axioms upper_ratio
#print axioms seven_twelve
#print axioms thirteen_twenty
end Bounds558
