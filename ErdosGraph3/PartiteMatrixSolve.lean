import ErdosGraph3.PartiteMatrixSquare

/-!
# Scaling by a root of the row budget

Take x such that the number of rows is at most x^t.
The quadratic inequality can be solved without dividing by
a row size or introducing a square root.
-/

noncomputable section
namespace Bounds1158.Matrix
open Finset Filter
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x : ℝ}

lemma Free.base (a : Free P R C 2 t) (p : 1 ≤ t) (z : 0 ≤ x) (h : (#R:ℝ) ≤ x^t) :
    (entries P R C:ℝ) ≤ x^(t-1)*#C + (↑(t-1 : ℕ):ℝ)*x^t := by
  let D := entries P R C - #R*(t-1)
  have b : D^t ≤ (#R)^(t-1) * (#C)^t :=
    (a.initial p).trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
  have i : (D:ℝ)^t ≤ (#R:ℝ)^(t-1)*(#C:ℝ)^t := by exact_mod_cast b
  have j : (D:ℝ) ≤ x^(t-1)*#C := by
    apply le_of_pow_le_pow_left₀ (by omega : t ≠ 0) (by positivity)
    rw [mul_pow,← pow_mul,mul_comm (t-1),pow_mul]
    exact i.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity))
  have f : (entries P R C:ℝ) ≤ D + (#R:ℝ)*↑(t-1 : ℕ) := by
    exact_mod_cast (show entries P R C ≤ D + #R*(t-1) by unfold D; omega)
  rw [mul_comm (↑(t-1 : ℕ):ℝ)]
  exact f.trans (add_le_add j (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

lemma solve {L N M A B D : ℝ} (y : 0 ≤ D) (z : 0 ≤ N) (a : 0 ≤ A)
    (h : L^2 ≤ N*(A*L + M*B)) (b : M*B ≤ A*D) : L ≤ A*N + D := by
  by_contra! i
  have p := mul_lt_mul_of_pos_left i (show 0 < L from lt_of_le_of_lt (by positivity) i)
  have q : A*N ≤ L := by linarith
  linarith only [p,h,mul_le_mul_of_nonneg_left b z,mul_le_mul_of_nonneg_right q y]

#print axioms Free.base
#print axioms solve
end Bounds1158.Matrix
