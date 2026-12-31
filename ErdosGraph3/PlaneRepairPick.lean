import ErdosGraph3.PlaneRepairWeight

/-!
# One deterministic repair step

Averaging the exponential potential over the points on the
next block gives a representative for which the potential
increases by a factor of at most exp(exp(r)/n).
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {r x y z : ℝ}

variable [Fintype L]

def total (r : ℝ) (f : L → ℕ) := ∑ j, weight r (f j)

lemma total_nn (r : ℝ) (f : L → ℕ) : 0 ≤ total r f :=
  sum_nonneg fun _ _ => (weight_pos _ _).le

lemma Family.pick (h : Family A n) (r : ℝ) (i : L) (f : L → ℕ) :
    ∃ p ∈ A i, total r (bump A i p f) ≤ exp (exp r/n) * total r f := by
  have v : 0 < (n:ℝ) := by exact_mod_cast h.pos
  have g : (n:ℝ)+exp r ≤ (n:ℝ)*exp (exp r/n) := by
    have a := mul_le_mul_of_nonneg_left (add_one_le_exp (exp r/n)) v.le
    rw [mul_add,mul_div_cancel₀ _ v.ne',mul_one,add_comm] at a
    exact a
  apply exists_le_of_sum_le (g := fun _ => exp (exp r/n) * total r f)
    (card_pos.mp (by rw [h.uniform]; exact h.pos))
  rw [sum_const,h.uniform,nsmul_eq_mul,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g (total_nn r f))
  unfold total
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j _ => h.per_block r i j f
#print axioms total_nn
#print axioms Family.pick
end Bounds1159
