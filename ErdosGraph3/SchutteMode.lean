import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# A lower bound on the modal binomial term

With success probability n/m, the probability of exactly n successes in
m trials is at least 1/(m+1). We first prove this without division.
-/

namespace Bounds902.Sample
open Finset

private def term (m n i : ℕ) := n^i*(m-n)^(m-i)*m.choose i

private theorem step_eq {m n i : ℕ} (lt : i < m) :
    (i+1)*(m-n)*term m n (i+1) = n*(m-i)*term m n i := by
  unfold term
  have d : m-i = m-(i+1)+1 := by omega
  conv_rhs => rw [d,pow_succ]
  have c := Nat.choose_succ_right_eq m i
  calc
    _ = n*n^i*(m-n)^(m-(i+1)+1)*(m.choose (i+1)*(i+1)) := by ring
    _ = _ := by rw [c,d]; ring

private theorem mode {m n : ℕ} (hm : n < m) (i : ℕ) (le : i ≤ m) :
    term m n i ≤ term m n n := by
  rcases le_total i n with low | high
  · refine Nat.decreasingInduction
      (motive := fun k _ => term m n k ≤ term m n n) ?_ (le_refl _) low
    intro j lt ih
    apply le_trans _ ih
    have pos : 0 < (j+1)*(m-n) := Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [step_eq (lt.trans hm)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul lt (Nat.sub_le_sub_left lt.le m))
  · induction i, high using Nat.le_induction with
    | base => exact le_refl _
    | succ i ge ih =>
      apply le_trans _ (ih (by omega))
      have pos : 0 < (i+1)*(m-n) := Nat.mul_pos (by omega) (by omega)
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [step_eq le]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul (ge.trans (Nat.le_succ _)) (Nat.sub_le_sub_left ge m))

theorem modal_mass {m n : ℕ} (hm : n < m) :
    m^m ≤ (m+1)*(n^n*(m-n)^(m-n)*m.choose n) := by
  calc
    _ = (n+(m-n))^m := by rw [Nat.add_sub_of_le hm.le]
    _ = ∑ i ∈ range (m+1), term m n i := by rw [add_pow]; rfl
    _ ≤ ∑ _i ∈ range (m+1), term m n n :=
      sum_le_sum fun i hi => mode hm i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by simp [term]

end Bounds902.Sample
