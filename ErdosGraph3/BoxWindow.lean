import ErdosGraph3.BoxMarch

/-!
# A window of consecutive acceptable shifts

Write d for the difference of input layers, x for the difference
of the counts in the main block and y for the increase in the
auxiliary count. Put H = a−1. If y is positive and both the head
and first block fail to separate, the missing correction lies in
the union of y consecutive intervals of length 2H.
-/

namespace Bounds609.Box

structure Valid (t r a : ℕ) : Prop where
  low : 2 ≤ a
  size : t ≤ a
  extra : 2 ≤ r → 4 ≤ a ∧ t + 5 ≤ 2*a ∧ t + 10 ≤ 3*a

theorem window {a t d x y : ℤ} (ha : 2 ≤ a) (ht : t ≤ a)
    (hr : 2 ≤ y → 4 ≤ a ∧ t + 5 ≤ 2*a ∧ t + 10 ≤ 3*a)
    (hd : -1 ≤ d ∧ d ≤ 1) (hx : -t ≤ x ∧ x ≤ t) (hy : 1 ≤ y)
    (head : ¬ Hit 0 (d + 2*x))
    (lo : -1 ≤ d+y+2*x) (hi : d+y ≤ 1 → d+y+2*x ≤ 1) :
    -(2*(a-1))*(y-1) ≤ a*d - x - 3*(y-1) ∧
    a*d - x - 3*(y-1) ≤ a-1 := by
  unfold Hit at head
  rcases eq_or_lt_of_le hy with rfl|h₂
  · rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl|rfl|rfl <;>
      simp only [mul_neg,mul_zero,mul_one,sub_self] <;> omega
  obtain ⟨ha',ht',hu⟩ := hr (by omega)
  have hupp : a*d ≤ a := by nlinarith
  constructor
  · suffices h : -(2*a-5)*(y-1) ≤ a*d - x by linarith
    rcases eq_or_lt_of_le (show 2 ≤ y by omega) with rfl|h₃
    · rw [show (2:ℤ)-1 = 1 by rfl,mul_one]
      rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl|rfl|rfl <;>
        simp only [mul_neg,mul_zero,mul_one] <;> omega
    · have hz : 0 ≤ (2*a-5)*(y-3) := mul_nonneg (by omega) (by omega)
      have hl : -a ≤ a*d := by nlinarith
      linarith
  · omega

theorem ready {t r a : ℕ} (hv : Valid t r a) {b c : Bits t} {d y : ℤ}
    (hd : -1 ≤ d ∧ d ≤ 1) (hy : 1 ≤ y) (hy' : y ≤ r)
    (head : ¬ Hit 0 (d + 2*(count c - count b))) (q : Quiet b c (d+y)) :
    -(2*((a:ℤ)-1))*(y-1) ≤ a*d - (count c - count b) - 3*(y-1) ∧
    (a:ℤ)*d - (count c - count b) - 3*(y-1) ≤ (a:ℤ)-1 := by
  have ⟨h1,h2,h3⟩ := hv
  have hb := count_range b
  have hc := count_range c
  exact window (t := t) (by omega) (by omega)
    (fun h => by have := h3 (by omega); omega) hd (by omega) hy head
    (q.barrier (by omega)) (fun h => (q.window (by omega) h).2)

#print axioms ready
end Bounds609.Box
