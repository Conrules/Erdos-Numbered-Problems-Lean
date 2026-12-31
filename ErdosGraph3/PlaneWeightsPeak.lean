import ErdosGraph3.PlaneWeightsTerm

/-!
# A square root saving at the largest term

Every point of the exponential series is bounded by
exp(1+x)/y when 0 < y ≤ √x. Sum a window of neighbouring
terms on the increasing side and use monotonicity on
the other side.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

lemma window (p : 0 < x) (v : 0 < y) (a : y^2 ≤ x)
    (w : (s:ℝ) ≤ x) (k : ℕ) (t : (k:ℝ) ≤ y) :
    term x s ≤ exp (k/y)*term x (s+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at t
    have h := ih (by linarith)
    have b := neighbour p v a (s := s+k) (by rw [Nat.cast_add];linarith)
    rw [Nat.cast_succ,add_div,exp_add,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left b (exp_pos _).le)

lemma peak_left (p : 0 < x) (v : 0 < y) (a : y^2 ≤ x) (w : (s:ℝ) ≤ x) :
    y*term x s ≤ exp 1*exp x := by
  let r := ⌊y⌋₊+1
  have b (k : ℕ) (e : k ∈ range r) : term x s ≤ exp 1 * term x (s+k) := by
    have l : (k:ℝ) ≤ y :=
      (Nat.cast_le.mpr (show k ≤ ⌊y⌋₊ from Nat.le_of_lt_succ (mem_range.mp e))).trans
        (Nat.floor_le v.le)
    exact (window p v a w k l).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ((div_le_one v).mpr l)) (term_nn p.le _))
  have c := sum_le_sum b
  rw [sum_const,card_range,nsmul_eq_mul,←mul_sum] at c
  have u : y ≤ (r:ℝ) := by
    rw [show r = ⌊y⌋₊+1 from rfl,Nat.cast_succ]
    exact (Nat.lt_floor_add_one y).le
  refine (mul_le_mul_of_nonneg_right u (term_nn p.le s)).trans (c.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have g : ∑ i ∈ range (s+r), term x i ≤ exp x := sum_le_exp_of_nonneg p.le _
  rw [sum_range_add] at g
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ => term_nn p.le i)).trans g

theorem peak (p : 0 < x) (v : 0 < y) (a : y^2 ≤ x) (s : ℕ) :
    y*term x s ≤ exp 1*exp x := by
  induction s with
  | zero => exact peak_left p v a (by simp [p.le])
  | succ s ih =>
    rcases le_total ((s:ℝ)+1) x with e|e
    · exact peak_left p v a (by rwa [Nat.cast_succ])
    exact (mul_le_mul_of_nonneg_left (decrease p.le e) v.le).trans ih
#print axioms window
#print axioms peak_left
#print axioms peak
end Bounds1159.Greedy
